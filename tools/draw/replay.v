`default_nettype none
`timescale 1ns / 1ps

// Replay one input row per clock and record outputs. On bidirectional pins, use the file level unless the chip drives the pin.
// simulate.py sets TOP from info.yaml.
module replay;

  reg clk = 0;
  reg rst_n = 0;
  reg [7:0] ui_in = 8'h04;
  reg [7:0] ext = 8'hff;
  wire [7:0] uo_out, uio_out, uio_oe;
  wire [7:0] uio_in = (uio_oe & uio_out) | (~uio_oe & ext);

  `TOP dut (
      .ui_in  (ui_in),
      .uo_out (uo_out),
      .uio_in (uio_in),
      .uio_out(uio_out),
      .uio_oe (uio_oe),
      .ena    (1'b1),
      .clk    (clk),
      .rst_n  (rst_n)
  );

  reg [8*512-1:0] in_name, out_name;
  integer fi, fo, n;
  reg [7:0] r, u, e;

  initial begin
    if (!$value$plusargs("in=%s", in_name) || !$value$plusargs("out=%s", out_name)) $fatal(1, "in= and out= are needed");
    fi = $fopen(in_name, "r");
    fo = $fopen(out_name, "w");
    n = $fscanf(fi, "%h %h %h", r, u, e);
    while (n == 3) begin
      rst_n = r[0];
      ui_in = u;
      ext = e;
      #20 $fwrite(fo, "%h %h %h\n", uo_out, uio_out, uio_oe);
      clk = 1;
      #20 clk = 0;
      n = $fscanf(fi, "%h %h %h", r, u, e);
    end
    $fclose(fo);
    $finish;
  end

endmodule
