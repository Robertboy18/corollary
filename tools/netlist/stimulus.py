"""Convert Lean scenarios to one row of inputs and expected outputs per clock.

A scenario (scenarios/*.json) has the words that the host writes or reads over SPI, each with the
clock in which the chip takes it. Its trace has the pins in every clock and the values that the host
gets, all from the model. test/test.py makes the SPI signals and the answers of the device at the
other end while the simulation runs. The simulations of the netlist read a file instead. So here all
of it is written out beforehand, with the timing of test/test.py: SCK has an eighth of the frequency
of the clock, a word is taken three clocks after its last rising edge, and MISO is compared in the
clocks with a rising edge of SCK.
"""
import json
import pathlib

SCENARIOS = pathlib.Path(__file__).resolve().parents[2] / "scenarios"
SCK = 8
RESET = 6                                                                # clocks in reset before each scenario
RUN, PINS, MISO, HIGH, FIRST = 1, 2, 4, 8, 16                            # flags: out of reset; compare the pins; compare MISO; MISO has to be 1; the first clock of a scenario


def line(flags, ui, uio, uio_out=0, uio_oe=0, uo_out=0):
    """One clock in hex digits. `uo_out` has the seven pins 7 to 1, as in the traces, because pin 0
    is MISO."""
    return f"{flags:02x}{ui:02x}{uio:02x}{uio_out:02x}{uio_oe:02x}{uo_out:02x}"


def lines(name):
    """The lines of one scenario, and how many words the host reads in it."""
    scenario = json.loads((SCENARIOS / f"{name}.json").read_text())
    trace = json.loads((SCENARIOS / f"{name}.trace.json").read_text())
    answer = {(clock, addr): value for clock, addr, value in trace["reads"]}
    words = {}
    for op in scenario["host"]:
        write = op["op"] == "write"
        start = op["cycle"] - (SCK // 2 + (39 if write else 7) * SCK + 3)
        words[start] = (write << 39 | op["addr"] << 32 | op.get("val", 0) & 0xFFFFFFFF, None if write else answer[op["cycle"], op["addr"]])
    out, start, word, value = [line(0, 4, 0)] * RESET, None, 0, None
    assert len(trace["rows"]) == scenario["cycles"]
    for clock, (row, uio_out, uio_oe, uo_out, pads) in enumerate(trace["rows"]):
        assert row == clock
        if clock in words:
            assert start is None or clock >= start + 40 * SCK + 4, f"{name}: two SPI words at once"
            start, (word, value) = clock, words[clock]
        flags, sck, mosi, cs_n = RUN | PINS | (FIRST if clock == 0 else 0), 0, 0, 1
        if start is not None and clock < start + 40 * SCK + 4:
            cs_n = 0
            bit, phase = divmod(clock - start, SCK)
            if bit < 40:
                sck, mosi = int(phase >= SCK // 2), word >> (39 - bit) & 1
                if phase == SCK // 2 and bit >= 8 and value is not None:
                    flags |= MISO | (HIGH if value >> (39 - bit) & 1 else 0)
        out.append(line(flags, (pads >> 15 & 31) << 3 | cs_n << 2 | mosi << 1 | sck, pads & 255, uio_out, uio_oe, uo_out))
    return out, sum(v is not None for _, v in words.values())


def parts(n):
    """All scenarios in `n` parts of about the same length: [[(name, lines, reads)]]."""
    names = sorted(p.name[:-len(".trace.json")] for p in SCENARIOS.glob("*.trace.json"))
    assert names, f"no scenarios in {SCENARIOS}"
    out = [[] for _ in range(n)]
    for s in sorted(((name, *lines(name)) for name in names), key=lambda s: (-len(s[1]), s[0])):
        min(out, key=lambda p: sum(len(x[1]) for x in p)).append(s)
    return out
