// After reset, replay one input row per clock and record machine 0 pins and registers before each edge.
`timescale 1ns/1ps
module tb;
  reg clk = 0, rst_n = 0; reg [15:0] mem [0:65535]; reg [7:0] ui = 8'hfc, uio = 8'hff;
  wire [7:0] uo, uioo, oe; integer k, n, f, from; reg [1023:0] fi, fo;
  tt_um_robertboy18_corollary dut(.ui_in(ui), .uo_out(uo), .uio_in(uio), .uio_out(uioo), .uio_oe(oe), .ena(1'b1), .clk(clk), .rst_n(rst_n));
  initial begin
    void'($value$plusargs("in=%s", fi)); void'($value$plusargs("out=%s", fo)); void'($value$plusargs("n=%d", n)); void'($value$plusargs("from=%d", from));
    $readmemh(fi, mem, 0, n - 1); f = $fopen(fo, "w");
    repeat (5) begin #20 clk = 1; #20 clk = 0; end
    rst_n = 1;
    for (k = 0; k < n; k = k + 1) begin
      {ui, uio} = mem[k]; #20;
      if (k >= from) $fwrite(f, "%02x %08x %08x %08x %08x %x\n", uo[7:1], dut.sm[0].u_sm.x, dut.sm[0].u_sm.y, dut.sm[0].u_sm.isr, dut.sm[0].u_sm.osr, dut.sm[0].u_sm.u_rx.count);
      clk = 1; #20 clk = 0;
    end
    for (k = 0; k < 4; k = k + 1) $fwrite(f, "%08x\n", dut.sm[0].u_sm.u_rx.mem[k]);
    $fclose(f); $finish;
  end
endmodule
