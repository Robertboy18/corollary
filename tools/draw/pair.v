`default_nettype none
`timescale 1ps / 1ps

// Connect two independently clocked chips on GPIO 0–7. Each row of `a` gives chip a’s reset, SPI pins and half-period in ps.
// Read `b` the same way. Write one response per b clock to `out`. Undriven wires use `rest`.
// Used by simulate_link.py, which defines TOP as the top module that info.yaml names.
module pair;

  reg clk_a = 0, clk_b = 0, rst_a = 0, rst_b = 0;
  reg [7:0] ui_a = 8'hfc, ui_b = 8'hfc, rest = 8'hff;
  wire [7:0] uo_a, uo_b, out_a, out_b, oe_a, oe_b;
  wire [7:0] wires = (oe_a & out_a) | (~oe_a & oe_b & out_b) | (~oe_a & ~oe_b & rest);

  `TOP a (.ui_in(ui_a), .uo_out(uo_a), .uio_in(wires), .uio_out(out_a), .uio_oe(oe_a), .ena(1'b1), .clk(clk_a), .rst_n(rst_a));
  `TOP b (.ui_in(ui_b), .uo_out(uo_b), .uio_in(wires), .uio_out(out_b), .uio_oe(oe_b), .ena(1'b1), .clk(clk_b), .rst_n(rst_b));

  reg [8*512-1:0] name_a, name_b, name_out;
  integer fa, fb, fo, na, nb, half_a, half_b;
  reg [7:0] ra, rb, ua, ub;

  initial begin
    if (!$value$plusargs("a=%s", name_a) || !$value$plusargs("rest=%h", rest)) $fatal(1, "a=, b=, out= and rest= are needed");
    fa = $fopen(name_a, "r");
    na = $fscanf(fa, "%h %h %d", ra, ua, half_a);
    while (na == 3) begin
      rst_a = ra[0];
      ui_a = ua;
      #(half_a) clk_a = 1;
      #(half_a) clk_a = 0;
      na = $fscanf(fa, "%h %h %d", ra, ua, half_a);
    end
  end

  initial begin
    if (!$value$plusargs("b=%s", name_b) || !$value$plusargs("out=%s", name_out)) $fatal(1, "a=, b=, out= and rest= are needed");
    fb = $fopen(name_b, "r");
    fo = $fopen(name_out, "w");
    nb = $fscanf(fb, "%h %h %d", rb, ub, half_b);
    while (nb == 3) begin
      rst_b = rb[0];
      ui_b = ub;
      #(half_b) $fwrite(fo, "%h\n", uo_b);
      clk_b = 1;
      #(half_b) clk_b = 0;
      nb = $fscanf(fb, "%h %h %d", rb, ub, half_b);
    end
    $fclose(fo);
    $finish;
  end

endmodule
