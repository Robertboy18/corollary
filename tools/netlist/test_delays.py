#!/usr/bin/env python3
"""Does delays.py catch missing delays?

    test_delays.py [<netlist.v> <directory of pdk.sh> <delays.sdf>]

This takes one delay out of the file at a time, starts delays.py with what is left, and wants an
error that says which one is missing. With the whole file delays.py has to get as far as Icarus
Verilog. There it stops, because IVERILOG is a directory in which every tool fails, so nothing is
simulated.

With the files of a layout this takes a minute or two. Without arguments it uses the four cells
below, and takes seconds. The layout tool chooses the names of the cells, so nothing here may depend
on a name. That's why the clock buffer below isn't called clkbuf_0_clk, as it is in the layout from
our GitHub workflow. The clock pin also goes to an antenna diode there, a fifth cell that only
protects the chip while it is made and has no delay of its own.
"""
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
NETLIST = r"""module tt_um_robertboy18_corollary (clk, rst_n, ui_in, uo_out);
 input clk;
 input rst_n;
 input [0:0] ui_in;
 output [0:0] uo_out;

 sg13cmos5l_antennanp ANTENNA_1 (.A(clk));
 sg13cmos5l_buf_1 clock_buffer_0 (.A(clk),
    .X(net1));
 sg13cmos5l_nand2_1 _1_ (.Y(net2),
    .A(net3),
    .B(ui_in[0]));
 sg13cmos5l_dfrbpq_1 \r[0]$_DFF_PN0_  (.RESET_B(rst_n),
    .D(net2),
    .Q(net3),
    .CLK(net1));
 sg13cmos5l_mux2_1 _2_ (.S(ui_in[0]),
    .A0(net3),
    .A1(net2),
    .X(uo_out[0]));
endmodule
"""
MODELS = """module sg13cmos5l_antennanp (A);
	input A;
endmodule
module sg13cmos5l_buf_1 (X, A);
	output X;
	input A;
	specify
		(A => X) = 0;
	endspecify
endmodule
module sg13cmos5l_nand2_1 (Y, A, B);
	output Y;
	input A, B;
	specify
		(A => Y) = 0;
		(B => Y) = 0;
	endspecify
endmodule
module sg13cmos5l_mux2_1 (X, A0, A1, S);
	output X;
	input A0, A1, S;
	specify
		(A0 => X) = 0;
		(A1 => X) = 0;
		if (A0 == 1'b0 && A1 == 1'b1)
			(S => X) = 0;
		ifnone (S => X) = 0;
		if (A0 == 1'b1 && A1 == 1'b0)
			(S => X) = 0;
	endspecify
endmodule
module sg13cmos5l_dfrbpq_1 (Q, CLK, D, RESET_B);
	output Q;
	input CLK, D, RESET_B;
	specify
		(negedge RESET_B => (Q+:1'b0)) = 0;
		(posedge CLK => (Q+:D)) = 0;
	endspecify
endmodule
"""
BOTH = "(0.100:0.110:0.120) (0.200:0.210:0.220)"
WIRES = ["clk ANTENNA_1.A", "clk clock_buffer_0.A", "_1_.Y r\\[0\\]\\$_DFF_PN0_.D", "clock_buffer_0.X r\\[0\\]\\$_DFF_PN0_.CLK", "rst_n r\\[0\\]\\$_DFF_PN0_.RESET_B",
         "r\\[0\\]\\$_DFF_PN0_.Q _1_.A", "ui_in[0] _1_.B", "r\\[0\\]\\$_DFF_PN0_.Q _2_.A0", "_1_.Y _2_.A1", "ui_in[0] _2_.S", "_2_.X uo_out[0]"]
ONE, OTHER = "A0 == 1'b1 && A1 == 1'b0", "A0 == 1'b0 && A1 == 1'b1"        # the conditions of a multiplexer for two of its paths from S to X (the third one is for all other cases)
CELLS = [("buf_1", "clock_buffer_0", [f"IOPATH A X {BOTH}"]), ("nand2_1", "_1_", [f"IOPATH A Y {BOTH}", f"IOPATH B Y {BOTH}"]),
         ("mux2_1", "_2_", [f"IOPATH A0 X {BOTH}", f"IOPATH A1 X {BOTH}", f"COND {ONE}\n     (IOPATH S X {BOTH})", f"IOPATH S X {BOTH}", f"COND {OTHER}\n     (IOPATH S X {BOTH})"]),
         ("dfrbpq_1", "r\\[0\\]\\$_DFF_PN0_", ["IOPATH RESET_B Q () (0.200:0.210:0.220)", f"IOPATH CLK Q {BOTH}"])]


def small(where):
    """The files of a layout with these four cells, in the format of OpenROAD and OpenSTA, which
    write them for a real one."""
    def cell(kind, name, lines):
        """The entry of one cell in the delay file."""
        return "\n".join([" (CELL", f'  (CELLTYPE "{kind}")', f"  (INSTANCE{name})", "  (DELAY", "   (ABSOLUTE", *(f"    ({x})" for x in lines), "   )", "  )", " )", ""])
    sdf = '(DELAYFILE\n (SDFVERSION "3.0")\n (DIVIDER .)\n (TIMESCALE 1ns)\n' + cell("tt_um_robertboy18_corollary", "", [f"INTERCONNECT {w} {BOTH}" for w in WIRES])
    sdf += "".join(cell("sg13cmos5l_" + kind, " " + name, paths) for kind, name, paths in CELLS) + ")\n"
    for name, text in (("netlist.v", NETLIST), ("sg13cmos5l_stdcell.v", MODELS), ("delays.sdf", sdf)):
        (where / name).write_text(text)
    return where / "netlist.v", where, where / "delays.sdf"


def cases(netlist, sdf):
    """All cases, each as (what is missing, the delay file without it, what delays.py has to say).
    Nothing is missing in the first one."""
    def change(pattern, new):
        """The delay file with a change in the only place that has this pattern. The first group of
        the pattern stays, and `new` replaces the rest."""
        text, n = re.subn(pattern, lambda m: m[1] + new, sdf, flags=re.M | re.S)
        assert n == 1, f"{n} places in the delay file for {pattern}"
        return text
    gate = re.search(r"^\s*sg13cmos5l_nand2_1 (\w+) \(", netlist, re.M)[1]
    flop, mux = (re.search(rf'\(CELLTYPE "sg13cmos5l_{kind}"\)\s*\(INSTANCE (\S+)\)', sdf)[1] for kind in ("dfrbpq_1", "mux2_1"))
    pin = re.search(r"\(INTERCONNECT \S+ (uo_out\[\d+\]) ", sdf)[1]
    clock = next(end for end in re.findall(r"\(INTERCONNECT clk (\S+) ", sdf) if f"(INSTANCE {end.rpartition('.')[0]})" in sdf)      # an antenna diode has no delay
    wire = lambda end, new: change(rf"^( *\(INTERCONNECT \S+ {re.escape(end)}) [^\n]*$", f" {new})")
    s_to_x = lambda line, new="": change(rf"(\(INSTANCE {re.escape(mux)}\)\n(?:[^\n]*\n)*?){line}\n", new)
    path = lambda cell, a, y, new: change(rf"(\(INSTANCE {re.escape(cell)}\)\n[^\n]*\n[^\n]*\n(?: *\(IOPATH [^\n]*\n)*? *\(IOPATH {a} {y}) [^\n]*$", f" {new})")
    yield "nothing", sdf, None
    yield "the only wire to the first clock buffer has () ()", wire(clock, "() ()"), f"on the wire to {clock}".replace("\\", "")
    yield "one of the two wires to a NAND gate has () ()", wire(f"{gate}.B", "() ()"), f"on the wire to {gate}.B"
    yield "a wire has a delay for the rise only", wire(f"{gate}.A", "(0.100:0.110:0.120) ()"), f"a fall on the wire to {gate}.A"
    yield "a wire has colons and no numbers", wire(f"{gate}.A", "(::) (::)"), f"on the wire to {gate}.A"
    yield "a wire has only the smallest value of each edge", wire(f"{gate}.A", "(0.100::) (0.200::)"), f"on the wire to {gate}.A"
    yield "the wire to an output pin has () ()", wire(pin, "() ()"), f"on the wire to {pin}"
    yield "a wire is not in the file", change(rf"(\n) *\(INTERCONNECT \S+ {re.escape(gate)}\.A [^\n]*\n", ""), f"on the wire to {gate}.A"
    yield "a path of a NAND gate has () ()", path(gate, "A", "Y", "() ()"), f"from A to Y of {gate}"
    yield "a path has a delay for the fall only", path(gate, "B", "Y", "() (0.200:0.210:0.220)"), f"a rise from B to Y of {gate}"
    yield "one of two entries for a path has () ()", path(gate, "A", "Y", f"{BOTH})\n    (IOPATH A Y () ()"), f"from A to Y of {gate}"
    yield "one of a multiplexer's three delays from S to X is not in the file", s_to_x(rf" *\(COND {ONE}\n[^\n]*"), f"from S to X of {mux} if {ONE}"
    yield "the one of these three without a condition is not in the file", s_to_x(r" *\(IOPATH S X(?: \([^()]*\))+\)"), f"from S to X of {mux}"
    yield "one of these three is in the file twice, and another one is not", s_to_x(rf" *\(COND {ONE}", f"    (COND {OTHER}\n"), f"from S to X of {mux} if {ONE}"
    yield "the reset of a register has () ()", path(flop, "RESET_B", "Q", "() ()"), f"a fall from RESET_B to Q of {flop}".replace("\\", "")
    yield "a cell is not in the file", change(rf'()^ \(CELL\n  \(CELLTYPE "\w+"\)\n  \(INSTANCE {re.escape(gate)}\)\n.*?^ \)\n', ""), f"from A to Y of {gate}"


def main():
    """Run delays.py on every case."""
    if len(sys.argv) not in (1, 4):
        sys.exit(__doc__)
    with tempfile.TemporaryDirectory() as work:
        work = pathlib.Path(work)
        netlist, pdk, sdf = map(pathlib.Path, sys.argv[1:]) if sys.argv[1:] else small(work)
        (work / "icarus").mkdir()
        (work / "icarus/iverilog-vpi").symlink_to(shutil.which("false"))
        bad = 0
        for what, text, says in cases(netlist.read_text(), sdf.read_text()):
            (work / "less.sdf").write_text(text)
            r = subprocess.run([sys.executable, str(HERE / "delays.py"), str(netlist), str(pdk), str(work / "less.sdf"), "slow", "--work", str(work / "run")], capture_output=True, text=True,
                               env={**os.environ, "IVERILOG": str(work / "icarus")})
            last = (r.stdout + r.stderr).strip().split("\n")[-1]
            good = r.returncode == 1 and ("missing in the file" in last and last.endswith(says) if says else "iverilog-vpi failed" in last)
            bad += not good
            print(f"{'ok' if good else 'WRONG'}: missing: {what}; delays.py: {last if says else 'gets as far as Icarus' if good else last}", flush=True)
    sys.exit(f"delays.py is wrong about {bad} of them" if bad else 0)


if __name__ == "__main__":
    main()
