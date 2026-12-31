// Tiny Tapeout pin map for the Corollary protocol engine.
//
// Pins:
//   ui_in[0]  host SPI SCK        uo_out[0]  host SPI MISO
//   ui_in[1]  host SPI MOSI       uo_out[7:1] virtual GPIO 8..14 (output only)
//   ui_in[2]  host SPI CS_n       uio[7:0]   virtual GPIO 0..7 (bidirectional)
//   ui_in[7:3] virtual GPIO 15..19 (input only)
//
// Everything below the SPI port is a transcription of lean/Corollary/Chip.lean.

`default_nettype none

module tt_um_robertboy18_corollary (
    input  wire [7:0] ui_in,
    output wire [7:0] uo_out,
    input  wire [7:0] uio_in,
    output wire [7:0] uio_out,
    output wire [7:0] uio_oe,
    input  wire       ena,
    input  wire       clk,
    input  wire       rst_n
);
  // Number of state machines built.  The register map always has four slots; slots at or
  // above NSM read back reset defaults and ignore writes, exactly as the Lean model does.
  localparam integer NSM = 3;

  // ------------------------------------------------------------------ host port
  wire [6:0]  h_addr;
  wire        h_rd, h_wr;
  wire [31:0] h_wdata;
  reg  [31:0] h_rdata;
  wire        miso;

  corollary_host_spi u_spi (
    .clk(clk), .rst_n(rst_n),
    .sck(ui_in[0]), .mosi(ui_in[1]), .cs_n(ui_in[2]), .miso(miso),
    .addr(h_addr), .rd_strobe(h_rd), .rdata(h_rdata),
    .wr_strobe(h_wr), .wdata(h_wdata)
  );

  // address decode
  wire        a_ctrl      = (h_addr == 7'h00);
  wire        a_fstat     = (h_addr == 7'h01);
  wire        a_fdebug    = (h_addr == 7'h02);
  wire        a_flevel    = (h_addr == 7'h03);
  wire        a_irq       = (h_addr == 7'h04);
  wire        a_irqforce  = (h_addr == 7'h05);
  wire        a_gpioin    = (h_addr == 7'h06);
  wire        a_gpioout   = (h_addr == 7'h07);
  wire        a_gpiooe    = (h_addr == 7'h08);
  wire        a_oeinv     = (h_addr == 7'h09);
  wire        a_outinv    = (h_addr == 7'h0A);
  wire        a_id        = (h_addr == 7'h0B);
  wire        a_version   = (h_addr == 7'h0C);
  wire        a_ininv     = (h_addr == 7'h0D);
  wire        a_txf       = (h_addr[6:2] == 5'b00100);       // 0x10..0x13
  wire        a_rxf       = (h_addr[6:2] == 5'b00101);       // 0x14..0x17
  wire        a_sm        = (h_addr[6:5] == 2'b01);          // 0x20..0x3F
  wire [1:0]  a_sm_idx    = h_addr[4:3];
  wire [2:0]  a_sm_reg    = h_addr[2:0];
  wire        a_imem      = h_addr[6] & ~h_addr[5];            // 0x40..0x5F
  wire [4:0]  a_imem_idx  = h_addr[4:0];

  // ------------------------------------------------------------------ shared registers
  // The model's pin registers are 32 bits wide, but only these bits can ever be observed: pin
  // values of GPIO 0..19 (pads, GPIO_OUT, what programs read back) and directions of GPIO 0..7
  // (uio_oe, GPIO_OE).  Storing just those lets synthesis remove the rest of the pin chain.
  reg  [19:0] pins_out;
  reg  [7:0]  pins_dir;
  reg  [7:0]  irq;
  reg  [3:0]  sm_enable;
  reg  [7:0]  oe_inv;
  reg  [14:0] out_inv;
  reg  [19:0] in_inv;
  reg  [19:0] sync1, sync2;
  reg  [15:0] imem [0:31];   // program memory, one register per word (generate below)

  // GPIO 8..14 feed their driven, post-inversion outputs into the input synchronizer.
  // They have no external input pads; program reads still use pins_out (below).
  wire [19:0] pads = {ui_in[7:3], uo_out[7:1], uio_in};

  // what programs see: pads after input inversion (padsSeen), driven values of output only pins
  wire [19:0] pads_seen = sync2 ^ in_inv;
  wire [31:0] pins_view = ({12'd0, pads_seen} & 32'h000F80FF) | ({12'd0, pins_out} & 32'h00007F00);

  // ------------------------------------------------------------------ per-machine config
  // only the defined bits are stored; reserved bits read back as zero
  reg [15:0] cfg_clkdiv    [0:3];   // one register set per slot (generate below)
  reg [20:0] cfg_execctrl  [0:3];
  reg [16:0] cfg_shiftctrl [0:3];
  reg [31:0] cfg_pinctrl   [0:3];
  reg [31:0] cfg_crcpoly   [0:3];

  // host strobes per machine
  wire [NSM-1:0] host_exec_we, host_pc_we, host_crc_we, txf_we, rxf_re;
  wire [NSM-1:0] restart_v    = (h_wr & a_ctrl) ? h_wdata[4 +: NSM] : {NSM{1'b0}};
  wire [NSM-1:0] clkrestart_v = (h_wr & a_ctrl) ? h_wdata[8 +: NSM] : {NSM{1'b0}};
  wire           a_sm_built   = ({30'd0, a_sm_idx} < NSM);

  // chains
  wire [31:0] ch_out [0:4];
  wire [31:0] ch_dir [0:4];
  wire [7:0]  ch_irq [0:4];
  assign ch_out[0] = {12'd0, pins_out};
  assign ch_dir[0] = {24'd0, pins_dir};
  assign ch_irq[0] = irq;
  wire [31:0] ch_out_end = ch_out[4];
  wire [31:0] ch_dir_end = ch_dir[4];
  wire [7:0]  ch_irq_end = ch_irq[4];

  wire [4:0]  imem_addr [0:3];
  wire [15:0] imem_data [0:3];
  wire [31:0] rxf_rdata [0:3];
  wire [3:0]  tx_full, tx_empty, rx_full, rx_empty, stalled;
  wire [2:0]  tx_level [0:3];
  wire [2:0]  rx_level [0:3];
  wire [3:0]  fdebug   [0:3];
  wire [4:0]  sm_pc    [0:3];
  wire [15:0] sm_instr [0:3];
  wire [5:0]  sm_isrcnt [0:3];
  wire [5:0]  sm_osrcnt [0:3];
  wire [31:0] sm_crc   [0:3];

  genvar g;
  generate
    // slots without a machine: the defaults of a reset machine that never runs
    for (g = NSM; g < 4; g = g + 1) begin : nosm
      assign imem_addr[g] = 5'd0;
      assign imem_data[g] = imem[0];
      assign rxf_rdata[g] = 32'd0;
      assign tx_full[g] = 1'b0;  assign tx_empty[g] = 1'b1;
      assign rx_full[g] = 1'b0;  assign rx_empty[g] = 1'b1;
      assign tx_level[g] = 3'd0; assign rx_level[g] = 3'd0;
      assign fdebug[g] = 4'd0;   assign stalled[g] = 1'b0;
      assign sm_pc[g] = 5'd0;    assign sm_instr[g] = imem[0];
      assign sm_crc[g] = 32'd0;
      assign sm_isrcnt[g] = 6'd0; assign sm_osrcnt[g] = 6'd32;
      assign ch_out[g+1] = ch_out[g];
      assign ch_dir[g+1] = ch_dir[g];
      assign ch_irq[g+1] = ch_irq[g];
    end
    for (g = 0; g < NSM; g = g + 1) begin : sm
      assign host_exec_we[g] = h_wr & a_sm & (a_sm_idx == g) & (a_sm_reg == 3'd4);
      assign host_pc_we[g]   = h_wr & a_sm & (a_sm_idx == g) & (a_sm_reg == 3'd3);
      assign host_crc_we[g]  = h_wr & a_sm & (a_sm_idx == g) & (a_sm_reg == 3'd7);
      assign txf_we[g]       = h_wr & a_txf & (h_addr[1:0] == g);
      assign rxf_re[g]       = h_rd & a_rxf & (h_addr[1:0] == g);
      assign imem_data[g]    = imem[imem_addr[g]];

      corollary_sm #(.SM_ID(g)) u_sm (
        .clk(clk), .rst_n(rst_n),
        .en(sm_enable[g]), .restart(restart_v[g]), .clkdiv_restart(clkrestart_v[g]),
        .cfg_clkdiv(cfg_clkdiv[g]), .cfg_execctrl(cfg_execctrl[g]),
        .cfg_shiftctrl(cfg_shiftctrl[g]), .cfg_pinctrl(cfg_pinctrl[g]),
        .cfg_crcpoly(cfg_crcpoly[g]),
        .imem_addr(imem_addr[g]), .imem_data(imem_data[g]),
        .pins_in(pins_view),
        .pins_out_i(ch_out[g]), .pins_dir_i(ch_dir[g]),
        .pins_out_o(ch_out[g+1]), .pins_dir_o(ch_dir[g+1]),
        .irq_i(ch_irq[g]), .irq_o(ch_irq[g+1]),
        .host_exec_we(host_exec_we[g]), .host_exec_data(h_wdata[15:0]),
        .host_pc_we(host_pc_we[g]), .host_pc_data(h_wdata[4:0]),
        .host_crc_we(host_crc_we[g]), .host_crc_data(h_wdata),
        .txf_we(txf_we[g]), .txf_wdata(h_wdata),
        .rxf_re(rxf_re[g]), .rxf_rdata(rxf_rdata[g]),
        .tx_full(tx_full[g]), .tx_empty(tx_empty[g]),
        .rx_full(rx_full[g]), .rx_empty(rx_empty[g]),
        .tx_level(tx_level[g]), .rx_level(rx_level[g]),
        .fdebug(fdebug[g]),
        .fdebug_clr({ (h_wr & a_fdebug) & h_wdata[24+g], (h_wr & a_fdebug) & h_wdata[16+g],
                      (h_wr & a_fdebug) & h_wdata[8+g],  (h_wr & a_fdebug) & h_wdata[g] }),
        .stalled_o(stalled[g]), .pc_o(sm_pc[g]), .instr_o(sm_instr[g]), .crc_o(sm_crc[g]),
        .isr_cnt_o(sm_isrcnt[g]), .osr_cnt_o(sm_osrcnt[g])
      );
    end
  endgenerate

  // ------------------------------------------------------------------ read mux
  // Combinational: the SPI port latches h_rdata in the cycle rd_strobe is high, so every
  // value here reflects the state at the start of that cycle, as Chip.hostRead in the model.
  // FSTAT, FDEBUG and FLEVEL pack one nibble per machine slot; absent slots read defaults.
  wire [31:0] r_fstat  = {4'd0, tx_empty, 4'd0, tx_full, 4'd0, rx_empty, 4'd0, rx_full};
  wire [31:0] r_fdebug = {4'd0, fdebug[3][3], fdebug[2][3], fdebug[1][3], fdebug[0][3],
                          4'd0, fdebug[3][2], fdebug[2][2], fdebug[1][2], fdebug[0][2],
                          4'd0, fdebug[3][1], fdebug[2][1], fdebug[1][1], fdebug[0][1],
                          4'd0, fdebug[3][0], fdebug[2][0], fdebug[1][0], fdebug[0][0]};
  wire [31:0] r_flevel = {1'b0, rx_level[3], 1'b0, tx_level[3], 1'b0, rx_level[2], 1'b0, tx_level[2],
                          1'b0, rx_level[1], 1'b0, tx_level[1], 1'b0, rx_level[0], 1'b0, tx_level[0]};

  always @(*) begin
    h_rdata = 32'd0;
    if (a_ctrl)          h_rdata = {28'd0, sm_enable};
    else if (a_fstat)    h_rdata = r_fstat;
    else if (a_fdebug)   h_rdata = r_fdebug;
    else if (a_flevel)   h_rdata = r_flevel;
    else if (a_irq)      h_rdata = {24'd0, irq};
    else if (a_gpioin)   h_rdata = {12'd0, pads_seen};
    else if (a_gpioout)  h_rdata = {12'd0, pins_out};
    else if (a_gpiooe)   h_rdata = {24'd0, pins_dir};
    else if (a_oeinv)    h_rdata = {24'd0, oe_inv};
    else if (a_outinv)   h_rdata = {17'd0, out_inv};
    else if (a_id)       h_rdata = 32'h434F524F;
    else if (a_version)  h_rdata = 32'h00000003;
    else if (a_ininv)    h_rdata = {12'd0, in_inv};
    else if (a_rxf)      h_rdata = rxf_rdata[h_addr[1:0]];
    else if (a_sm) begin
      case (a_sm_reg)
        3'd0: h_rdata = {16'd0, cfg_clkdiv[a_sm_idx]};
        3'd1: h_rdata = {stalled[a_sm_idx], 10'd0, cfg_execctrl[a_sm_idx]};
        3'd2: h_rdata = {15'd0, cfg_shiftctrl[a_sm_idx]};
        3'd3: h_rdata = {10'd0, sm_osrcnt[a_sm_idx], 2'd0, sm_isrcnt[a_sm_idx], 3'd0, sm_pc[a_sm_idx]};
        3'd4: h_rdata = {16'd0, sm_instr[a_sm_idx]};
        3'd5: h_rdata = cfg_pinctrl[a_sm_idx];
        3'd6: h_rdata = cfg_crcpoly[a_sm_idx];
        default: h_rdata = sm_crc[a_sm_idx];
      endcase
    end
  end

  // ------------------------------------------------------------------ shared state update
  // Order matches Chip.step: the machine chain produces the next pin, direction and interrupt
  // registers; a host write in the same cycle overrides them; the synchronizers shift last.
  always @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      pins_out <= 20'd0; pins_dir <= 8'd0; irq <= 8'd0;
      sm_enable <= 4'd0; oe_inv <= 8'd0; out_inv <= 15'd0; in_inv <= 20'd0;
      sync1 <= 20'd0; sync2 <= 20'd0;
    end else begin
      // machines first
      pins_out <= ch_out_end[19:0];
      pins_dir <= ch_dir_end[7:0];
      irq      <= ch_irq_end;
      // then host writes, which take priority
      if (h_wr) begin
        if (a_ctrl)     sm_enable <= h_wdata[3:0];
        if (a_irq)      irq <= ch_irq_end & ~h_wdata[7:0];
        if (a_irqforce) irq <= ch_irq_end | h_wdata[7:0];
        if (a_oeinv)    oe_inv <= h_wdata[7:0];
        if (a_outinv)   out_inv <= h_wdata[14:0];
        if (a_ininv)    in_inv <= h_wdata[19:0];
      end
      sync2 <= sync1;
      sync1 <= pads;
    end
  end


  // ------------------------------------------------------------------ program memory
  // One asynchronously reset register per word, written when addressed.  Reads are plain
  // array indexes so that synthesis builds mux trees (an indexed part-select of a flat vector
  // becomes a shifter and cost 6 ns on the critical path in an earlier build).
  genvar w;
  generate
    for (w = 0; w < 32; w = w + 1) begin : pm
      always @(posedge clk or negedge rst_n) begin
        if (!rst_n) imem[w] <= 16'd0;
        else if (h_wr && a_imem && a_imem_idx == w) imem[w] <= h_wdata[15:0];
      end
    end
  endgenerate

  // ------------------------------------------------------------------ configuration slots
  genvar c;
  generate
    for (c = 0; c < 4; c = c + 1) begin : cfg
      always @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
          cfg_clkdiv[c]    <= 16'd1;
          cfg_execctrl[c]  <= 21'h0003E0;   // wrap_top = 31
          cfg_shiftctrl[c] <= 17'h0000C;    // shift right both ways
          cfg_pinctrl[c]   <= 32'h14000000; // set_count = 5
          cfg_crcpoly[c]   <= 32'd0;
        end else if (h_wr && a_sm && a_sm_built && a_sm_idx == c) begin
          case (a_sm_reg)
            3'd0: cfg_clkdiv[c]    <= h_wdata[15:0];
            3'd1: cfg_execctrl[c]  <= h_wdata[20:0];
            3'd2: cfg_shiftctrl[c] <= h_wdata[16:0];
            3'd5: cfg_pinctrl[c]   <= h_wdata;
            3'd6: cfg_crcpoly[c]   <= h_wdata;
            default: ;
          endcase
        end
      end
    end
  endgenerate

  // ------------------------------------------------------------------ outputs
  assign uio_out = pins_out[7:0] ^ out_inv[7:0];
  assign uio_oe  = pins_dir ^ oe_inv;
  assign uo_out  = {pins_out[14:8] ^ out_inv[14:8], miso};

  wire _unused = &{ena, ch_out_end[31:20], ch_dir_end[31:8], 1'b0};

endmodule

`default_nettype wire
