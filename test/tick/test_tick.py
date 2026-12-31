"""Compare one clock of src/corollary_sm.sv with Lean from random states.

The scenarios only reach states that a program gets into. Here the state itself is random.
`lake exe corollary tick <seed> <count> <file>` (lean/Corollary/Tick.lean) writes test vectors, each
with a state of the machine, its settings, an instruction, the FIFOs, the shared registers, the pins
and at most one access of the host, and with what the model says: the outputs before the clock edge,
and all registers and outputs after it. For each vector this test puts the state into corollary_sm
through the wrapper tick_tb.v, compares the outputs, gives it one clock edge, and compares every
register and output.

The file starts with three lines `in|pre|post name:width ...`, the first field in the top bits.
After that there's a line for each vector with the inputs, the expected `pre` and the expected
`post` in hexadecimal.
"""

import os
import time
from pathlib import Path

import cocotb
from cocotb.triggers import Timer

VECTORS = Path(os.environ.get("COROLLARY_TICK_VECTORS") or Path(__file__).resolve().parent / "vectors.txt")
MAX_REPORTS = 10


def parse_layout(line, tag):
    """`tag name:width ...` as a list of (name, width), and the total width."""
    words = line.split()
    assert words[0] == tag, f"expected a `{tag}` layout line, got {line[:40]!r}"
    fields = [(n, int(w)) for n, w in (word.split(":") for word in words[1:])]
    return fields, sum(w for _, w in fields)


def unpack(fields, value):
    """The values of the fields in a packed number, the first field in the top bits."""
    out = {}
    shift = sum(w for _, w in fields)
    for name, width in fields:
        shift -= width
        out[name] = (value >> shift) & ((1 << width) - 1)
    return out


def read(sig):
    """The value of a signal as a number, or as a string if a bit of it is X or Z."""
    v = sig.value
    return v.to_unsigned() if v.is_resolvable else str(v)


def diff(fields, got, exp):
    """The fields that differ, as strings `name: got ... expected ...`."""
    if not isinstance(got, int):
        return [f"unresolved value {got}"]
    g, e = unpack(fields, got), unpack(fields, exp)
    return [f"{n}: got {g[n]:#x} expected {e[n]:#x}" for n, _ in fields if g[n] != e[n]]


@cocotb.test()
async def test_tick(dut):
    """Every vector in the file, one clock each."""
    with open(VECTORS) as f:
        lay_in, w_in = parse_layout(f.readline(), "in")
        lay_pre, w_pre = parse_layout(f.readline(), "pre")
        lay_post, w_post = parse_layout(f.readline(), "post")
        assert (w_in, w_pre, w_post) == (len(dut.vec), len(dut.pre), len(dut.post)), \
            f"layout widths {(w_in, w_pre, w_post)} do not match the wrapper ports " \
            f"{(len(dut.vec), len(dut.pre), len(dut.post))}"

        dut.clk.value = 0
        dut.vec.value = 0
        dut.rst_n.value = 0
        await Timer(1, "ns")
        dut.rst_n.value = 1
        await Timer(1, "ns")

        count = 0
        bad = 0
        start = time.time()
        for line in f:
            stim, exp_pre, exp_post = (int(x, 16) for x in line.split())
            # put in the state and the inputs while the clock is low
            dut.clk.value = 0
            dut.vec.value = stim
            await Timer(1, "ns")
            got_pre = read(dut.pre)
            dut.clk.value = 1
            await Timer(1, "ns")
            got_post = read(dut.post)
            count += 1
            if got_pre != exp_pre or got_post != exp_post:
                bad += 1
                if bad <= MAX_REPORTS:
                    v = unpack(lay_in, stim)
                    dut._log.error(
                        f"vector {v['id']} (line {count + 3} of {VECTORS.name}): "
                        f"before the edge {diff(lay_pre, got_pre, exp_pre)}, "
                        f"after the edge {diff(lay_post, got_post, exp_post)}\n  stimulus: "
                        + " ".join(f"{n}={v[n]:#x}" for n, _ in lay_in))
        secs = time.time() - start
        dut._log.info(f"{count} vectors, {bad} mismatching, {secs:.1f} s, "
                      f"{count / max(secs, 1e-9):.0f} vectors/s")
        assert count > 0, f"no vectors in {VECTORS}"
        assert bad == 0, f"{bad} of {count} vectors differ from the model"
