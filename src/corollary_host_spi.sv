// Host SPI timing and frame format.
//
// Count rising edges from the start of each transaction.
// SPI mode 0 slave (SCK idles low, MOSI sampled on the rising edge, MISO updated on the
// falling edge), MSB first, one transaction per CS_n low period:
//
//   byte 0      : {rw, addr[6:0]}   rw = 1 write, 0 read
//   bytes 1..4  : 32-bit data, MSB first
//
// SCK, MOSI and CS_n cross two synchronizer stages before edge detection.
// Keep SCK at or below one eighth of the core clock.
// On rising edge 8, latch read data. A write commits one core clock after edge 40.
// rd_strobe lasts one cycle after the address byte and triggers the RX pop.
// wr_strobe lasts one cycle when the data word completes.

`default_nettype none

module corollary_host_spi (
    input  wire        clk,
    input  wire        rst_n,
    input  wire        sck,
    input  wire        mosi,
    input  wire        cs_n,
    output wire        miso,
    output reg  [6:0]  addr,
    output reg         rd_strobe,
    input  wire [31:0] rdata,
    output reg         wr_strobe,
    output reg  [31:0] wdata
);
  // synchronizers
  reg [1:0] sck_s, mosi_s, cs_s;
  always @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      sck_s  <= 2'b00;
      mosi_s <= 2'b00;
      cs_s   <= 2'b11;
    end else begin
      sck_s  <= {sck_s[0], sck};
      mosi_s <= {mosi_s[0], mosi};
      cs_s   <= {cs_s[0], cs_n};
    end
  end
  reg sck_d;
  always @(posedge clk or negedge rst_n) begin
    if (!rst_n) sck_d <= 1'b0;
    else sck_d <= sck_s[1];
  end
  wire sck_rise = sck_s[1] & ~sck_d;
  wire sck_fall = ~sck_s[1] & sck_d;
  wire selected = ~cs_s[1];

  reg [5:0]  bit_cnt;     // rising edges seen in this transaction, 0..40
  reg [30:0] shift_in;    // data received so far (the last bit comes straight from MOSI)
  reg        is_write;
  reg [31:0] shift_out;
  reg        miso_r;

  assign miso = miso_r;

  always @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      bit_cnt   <= 6'd0;
      shift_in  <= 31'd0;
      is_write  <= 1'b0;
      addr      <= 7'd0;
      rd_strobe <= 1'b0;
      wr_strobe <= 1'b0;
      wdata     <= 32'd0;
      shift_out <= 32'd0;
      miso_r    <= 1'b0;
    end else begin
      rd_strobe <= 1'b0;
      wr_strobe <= 1'b0;
      if (!selected) begin
        bit_cnt <= 6'd0;
        miso_r  <= 1'b0;
      end else begin
        if (sck_rise) begin
          shift_in <= {shift_in[29:0], mosi_s[1]};
          bit_cnt  <= bit_cnt + 6'd1;
          if (bit_cnt == 6'd7) begin
            // command byte complete: {rw, addr}
            is_write  <= shift_in[6];
            addr      <= {shift_in[5:0], mosi_s[1]};
            rd_strobe <= ~shift_in[6];
          end
          if (bit_cnt == 6'd39 && is_write) begin
            wdata     <= {shift_in[30:0], mosi_s[1]};
            wr_strobe <= 1'b1;
          end
        end
        if (sck_fall) begin
          // after the command byte, shift the read value out MSB first
          if (bit_cnt >= 6'd8 && bit_cnt < 6'd40) begin
            miso_r    <= shift_out[31];
            shift_out <= {shift_out[30:0], 1'b0};
          end else begin
            miso_r <= 1'b0;
          end
        end
        // capture the read value one cycle after rd_strobe (the register file answers
        // combinationally from the strobe cycle's address)
        if (rd_strobe) shift_out <= rdata;
      end
    end
  end

endmodule

`default_nettype wire
