// Compare the layout, including cell and wire delays, with Lean’s expected pins (tools/netlist/delays.py).
// Use a 40 ns clock. Drive inputs on falling edges and check outputs 1 ns before rising edges.
`timescale 1ns/1ps
module tb;
  parameter PARTS = 4, LINES = 200000;
  reg clk = 0, rst_n = 0, running = 0;
  reg [7:0] ui = 8'h04, uio = 0, flags;
  wire [7:0] uo, uio_out, uio_oe;
  tt_um_robertboy18_corollary dut (.clk(clk), .rst_n(rst_n), .ena(1'b1), .ui_in(ui), .uio_in(uio), .uo_out(uo), .uio_out(uio_out), .uio_oe(uio_oe));

  reg [47:0] line [0:LINES-1];
  integer me, out, i, scenario = -1, clocks = 0, differ = 0, bits = 0, wrong = 0, changes = 0;
  realtime rise = 0, late = 0;

  always begin
    #20 clk = 1; rise = $realtime;
    #20 clk = 0;
  end
  always @(uo or uio_out or uio_oe) if (running) begin
    changes = changes + 1;
    if ($realtime - rise > late) late = $realtime - rise;                   // the latest change after a clock edge
  end

  task report; begin
    if (scenario >= 0) $fdisplay(out, "scenario %0d %0d %0d %0d %0d %0d %0.3f", scenario, clocks, differ, bits, wrong, changes, late);
    $fflush(out);
    clocks = 0; differ = 0; bits = 0; wrong = 0; changes = 0; late = 0;
  end endtask

  initial begin
`ifdef SDF
    $sdf_annotate(`SDF, dut);
`endif
    me = $split(PARTS);
    out = $fopen({"part", "0" + me[7:0], ".out"}, "w");
    for (i = 0; i < LINES; i = i + 1) line[i] = 48'hx;
    $readmemh({"part", "0" + me[7:0], ".hex"}, line);
    @(negedge clk);
    for (i = 0; i < LINES && line[i][47] !== 1'bx; i = i + 1) begin
      {flags, ui, uio} = line[i][47:24];
      rst_n = flags[0];
      if (!flags[0]) running = 0;
      if (flags[4]) begin report; scenario = scenario + 1; end
      #19;
      if (flags[1]) begin
        clocks = clocks + 1;
        if ({uio_out, uio_oe, uo[7:1]} !== {line[i][23:8], line[i][6:0]}) begin
          differ = differ + 1;
          if (differ < 4) $fdisplay(out, "# scenario %0d, clock %0d: uio_out %b, uio_oe %b, uo_out[7:1] %b, expected %b", scenario, clocks - 1, uio_out, uio_oe, uo[7:1], line[i][23:0]);
        end
        running = 1;
      end
      if (flags[2]) begin
        bits = bits + 1;
        if (uo[0] !== flags[3]) wrong = wrong + 1;
      end
      @(negedge clk);
    end
    report;
    $fdisplay(out, "end");
    $fclose(out);
    if (me == 0) $gather;
    $finish;
  end
endmodule
