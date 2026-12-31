// After reset, read one input row per clock and record outputs before each edge.
`timescale 1ns/1ps
module tb;
  reg clk = 0, rst_n = 0; reg [15:0] mem [0:2097151]; reg [7:0] ui = 8'hfc, uio = 8'hff;
  wire [7:0] uo, uioo, oe; integer k, n, f; reg [1023:0] fi, fo;
  tt_um_robertboy18_corollary dut(.ui_in(ui), .uo_out(uo), .uio_in(uio), .uio_out(uioo), .uio_oe(oe), .ena(1'b1), .clk(clk), .rst_n(rst_n));
  initial begin
    void'($value$plusargs("in=%s", fi)); void'($value$plusargs("out=%s", fo)); void'($value$plusargs("n=%d", n));
    $readmemh(fi, mem, 0, n - 1); f = $fopen(fo, "w");
    repeat (5) begin #20 clk = 1; #20 clk = 0; end
    rst_n = 1;
    for (k = 0; k < n; k = k + 1) begin
      {ui, uio} = mem[k]; #20;
      $fwrite(f, "%02x %02x %02x %b\n", uioo, oe, uo[7:1], uo[0]);
      clk = 1; #20 clk = 0;
    end
    $fclose(f); $finish;
  end
endmodule
