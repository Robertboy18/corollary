`default_nettype none
`timescale 1ns / 1ps

// Compare one clock of src/corollary_sm.sv with Lean (lean/Corollary/Tick.lean and test_tick.py).
//
// `vec` carries one vector: the corollary_sm inputs for the clock, then the register contents to
// load.  Whenever `vec` changes, the registers of the three instances (SM_ID 0, 1, 2) and of
// their FIFOs are overwritten from it; the `id` field makes consecutive vectors differ.  `pre`
// is the combinational outputs of instance `sm` (read before the clock edge), `post` its
// registers and outputs (read after it).
//
// Field order, first field in the top bits, is the order of `Tick.Vec.stimulus`,
// `Tick.Vec.expected` in lean/Corollary/Tick.lean; the vector file repeats it in its header and
// test_tick.py checks the widths against the ports below.
//
// Two register groups have no defined value in the model and are reported as zero: FIFO entries
// above the level, and `exec_pending` while `exec_valid` is low.  FIFO entries are listed oldest
// first; the read pointer they are loaded at comes with the vector.

module tick_tb #(
    parameter integer PORT_W   = 314,  // id .. h_wdata
    parameter integer REG_W    = 484,  // pc .. rx_q3
    parameter integer STATUS_W = 117,  // imem_addr .. crc_o
    parameter integer IN_W     = PORT_W + REG_W + 4,
    parameter integer PRE_W    = 72 + STATUS_W,
    parameter integer POST_W   = REG_W + STATUS_W
) (
    input  wire              clk,
    input  wire              rst_n,
    input  wire [IN_W-1:0]   vec,
    output wire [PRE_W-1:0]  pre,
    output wire [POST_W-1:0] post
);

  // ------------------------------------------------------------------ corollary_sm inputs
  wire [31:0] id;
  wire [1:0]  sm;
  wire        en;
  wire [15:0] cfg_clkdiv;
  wire [20:0] cfg_execctrl;
  wire [16:0] cfg_shiftctrl;
  wire [31:0] cfg_pinctrl;
  wire [31:0] cfg_crcpoly;
  wire [15:0] imem_data;
  wire [31:0] pins_in;
  wire [31:0] pins_out_i;
  wire [31:0] pins_dir_i;
  wire [7:0]  irq_i;
  wire        h_wr, h_rd;
  wire [6:0]  h_addr;
  wire [31:0] h_wdata;

  assign {id, sm, en, cfg_clkdiv, cfg_execctrl, cfg_shiftctrl, cfg_pinctrl, cfg_crcpoly,
          imem_data, pins_in, pins_out_i, pins_dir_i, irq_i, h_wr, h_rd, h_addr, h_wdata}
         = vec[IN_W-1 -: PORT_W];

  // Host strobes: the address decode of src/tt_um_robertboy18_corollary.sv for one machine.
  wire       a_ctrl   = (h_addr == 7'h00);
  wire       a_fdebug = (h_addr == 7'h02);
  wire       a_txf    = (h_addr[6:2] == 5'b00100);
  wire       a_rxf    = (h_addr[6:2] == 5'b00101);
  wire       a_sm     = (h_addr[6:5] == 2'b01);
  wire [1:0] a_sm_idx = h_addr[4:3];
  wire [2:0] a_sm_reg = h_addr[2:0];

  wire [PRE_W-1:0]  pre_g  [0:2];
  wire [POST_W-1:0] post_g [0:2];
  assign pre  = pre_g[sm];
  assign post = post_g[sm];

  genvar g;
  generate
    for (g = 0; g < 3; g = g + 1) begin : m
      wire [4:0]  imem_addr;
      wire [31:0] pins_out_o, pins_dir_o;
      wire [7:0]  irq_o;
      wire [31:0] rxf_rdata;
      wire        tx_full, tx_empty, rx_full, rx_empty;
      wire [2:0]  tx_level, rx_level;
      wire [3:0]  fdebug;
      wire        stalled_o;
      wire [4:0]  pc_o;
      wire [5:0]  isr_cnt_o, osr_cnt_o;
      wire [15:0] instr_o;
      wire [31:0] crc_o;

      corollary_sm #(.SM_ID(g)) u (
        .clk(clk), .rst_n(rst_n),
        .en(en),
        .restart((h_wr & a_ctrl) ? h_wdata[4 + g] : 1'b0),
        .clkdiv_restart((h_wr & a_ctrl) ? h_wdata[8 + g] : 1'b0),
        .cfg_clkdiv(cfg_clkdiv), .cfg_execctrl(cfg_execctrl), .cfg_shiftctrl(cfg_shiftctrl),
        .cfg_pinctrl(cfg_pinctrl), .cfg_crcpoly(cfg_crcpoly),
        .imem_addr(imem_addr), .imem_data(imem_data),
        .pins_in(pins_in),
        .pins_out_i(pins_out_i), .pins_dir_i(pins_dir_i),
        .pins_out_o(pins_out_o), .pins_dir_o(pins_dir_o),
        .irq_i(irq_i), .irq_o(irq_o),
        .host_exec_we(h_wr & a_sm & (a_sm_idx == g) & (a_sm_reg == 3'd4)),
        .host_exec_data(h_wdata[15:0]),
        .host_pc_we(h_wr & a_sm & (a_sm_idx == g) & (a_sm_reg == 3'd3)),
        .host_pc_data(h_wdata[4:0]),
        .host_crc_we(h_wr & a_sm & (a_sm_idx == g) & (a_sm_reg == 3'd7)),
        .host_crc_data(h_wdata),
        .txf_we(h_wr & a_txf & (h_addr[1:0] == g)), .txf_wdata(h_wdata),
        .rxf_re(h_rd & a_rxf & (h_addr[1:0] == g)), .rxf_rdata(rxf_rdata),
        .tx_full(tx_full), .tx_empty(tx_empty), .rx_full(rx_full), .rx_empty(rx_empty),
        .tx_level(tx_level), .rx_level(rx_level),
        .fdebug(fdebug),
        .fdebug_clr({(h_wr & a_fdebug) & h_wdata[24 + g], (h_wr & a_fdebug) & h_wdata[16 + g],
                     (h_wr & a_fdebug) & h_wdata[8 + g],  (h_wr & a_fdebug) & h_wdata[g]}),
        .stalled_o(stalled_o), .pc_o(pc_o), .isr_cnt_o(isr_cnt_o), .osr_cnt_o(osr_cnt_o),
        .instr_o(instr_o), .crc_o(crc_o)
      );

      // ---------------------------------------------------------------- load
      always @(vec) begin : load
        reg [31:0] tq0, tq1, tq2, tq3, rq0, rq1, rq2, rq3;
        {u.pc, u.x, u.y, u.isr, u.osr, u.crc, u.isr_cnt, u.osr_cnt, u.delay,
         u.exec_pending, u.exec_valid, u.host_exec, u.irq_set_done, u.stalled, u.div_count,
         u.f_txstall, u.f_txover, u.f_rxunder, u.f_rxstall,
         u.u_tx.count, tq0, tq1, tq2, tq3,
         u.u_rx.count, rq0, rq1, rq2, rq3,
         u.u_tx.rd_ptr, u.u_rx.rd_ptr} = vec[REG_W+3:0];
        u.u_tx.wr_ptr = u.u_tx.rd_ptr + u.u_tx.count[1:0];
        u.u_rx.wr_ptr = u.u_rx.rd_ptr + u.u_rx.count[1:0];
        u.u_tx.mem[u.u_tx.rd_ptr]         = tq0;
        u.u_tx.mem[u.u_tx.rd_ptr + 2'd1]  = tq1;
        u.u_tx.mem[u.u_tx.rd_ptr + 2'd2]  = tq2;
        u.u_tx.mem[u.u_tx.rd_ptr + 2'd3]  = tq3;
        u.u_rx.mem[u.u_rx.rd_ptr]         = rq0;
        u.u_rx.mem[u.u_rx.rd_ptr + 2'd1]  = rq1;
        u.u_rx.mem[u.u_rx.rd_ptr + 2'd2]  = rq2;
        u.u_rx.mem[u.u_rx.rd_ptr + 2'd3]  = rq3;
      end

      // ---------------------------------------------------------------- observe
      wire [1:0] trd = u.u_tx.rd_ptr;
      wire [1:0] rrd = u.u_rx.rd_ptr;
      wire [2:0] tcn = u.u_tx.count;
      wire [2:0] rcn = u.u_rx.count;
      wire [1:0] trd1 = trd + 2'd1, trd2 = trd + 2'd2, trd3 = trd + 2'd3;
      wire [1:0] rrd1 = rrd + 2'd1, rrd2 = rrd + 2'd2, rrd3 = rrd + 2'd3;

      wire [REG_W-1:0] regs = {
        u.pc, u.x, u.y, u.isr, u.osr, u.crc, u.isr_cnt, u.osr_cnt, u.delay,
        u.exec_valid ? u.exec_pending : 16'd0, u.exec_valid, u.host_exec, u.irq_set_done,
        u.stalled, u.div_count,
        u.f_txstall, u.f_txover, u.f_rxunder, u.f_rxstall,
        tcn,
        (tcn > 3'd0) ? u.u_tx.mem[trd]  : 32'd0, (tcn > 3'd1) ? u.u_tx.mem[trd1] : 32'd0,
        (tcn > 3'd2) ? u.u_tx.mem[trd2] : 32'd0, (tcn > 3'd3) ? u.u_tx.mem[trd3] : 32'd0,
        rcn,
        (rcn > 3'd0) ? u.u_rx.mem[rrd]  : 32'd0, (rcn > 3'd1) ? u.u_rx.mem[rrd1] : 32'd0,
        (rcn > 3'd2) ? u.u_rx.mem[rrd2] : 32'd0, (rcn > 3'd3) ? u.u_rx.mem[rrd3] : 32'd0};

      wire [STATUS_W-1:0] status = {
        imem_addr, rxf_rdata, tx_full, tx_empty, rx_full, rx_empty, tx_level, rx_level, fdebug,
        stalled_o, pc_o, isr_cnt_o, osr_cnt_o, instr_o, crc_o};

      assign pre_g[g]  = {pins_out_o, pins_dir_o, irq_o, status};
      assign post_g[g] = {regs, status};
    end
  endgenerate

  wire _unused = &{id, 1'b0};

endmodule

`default_nettype wire
