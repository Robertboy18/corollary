// One programmable state machine.
//
// Compare this with SM.tick in lean/Corollary/SM.lean.
// Signal names follow the Lean model.
// *_w holds execOp’s working values. stall maps to ExecResult.stalled,
// jump_* to jumpTo and exec_next_* to execNext.
//
// See lean/Corollary/Chip.lean for ordering. The machine sees an RX pop
// immediately (rx_full_eff), but a TX push waits until the next cycle.
// Host register writes commit last and win ties.

`default_nettype none

module corollary_sm #(
    parameter integer SM_ID = 0
) (
    input  wire        clk,
    input  wire        rst_n,

    input  wire        en,
    input  wire        restart,
    input  wire        clkdiv_restart,

    input  wire [15:0] cfg_clkdiv,
    input  wire [20:0] cfg_execctrl,
    input  wire [16:0] cfg_shiftctrl,
    input  wire [31:0] cfg_pinctrl,
    input  wire [31:0] cfg_crcpoly,

    output wire [4:0]  imem_addr,
    input  wire [15:0] imem_data,

    input  wire [31:0] pins_in,
    input  wire [31:0] pins_out_i,
    input  wire [31:0] pins_dir_i,
    output wire [31:0] pins_out_o,
    output wire [31:0] pins_dir_o,
    input  wire [7:0]  irq_i,
    output wire [7:0]  irq_o,

    input  wire        host_exec_we,
    input  wire [15:0] host_exec_data,
    input  wire        host_pc_we,
    input  wire [4:0]  host_pc_data,
    input  wire        host_crc_we,
    input  wire [31:0] host_crc_data,

    input  wire        txf_we,
    input  wire [31:0] txf_wdata,
    input  wire        rxf_re,
    output wire [31:0] rxf_rdata,
    output wire        tx_full,
    output wire        tx_empty,
    output wire        rx_full,
    output wire        rx_empty,
    output wire [2:0]  tx_level,
    output wire [2:0]  rx_level,

    // {txstall, txover, rxunder, rxstall}
    output wire [3:0]  fdebug,
    input  wire [3:0]  fdebug_clr,

    output wire        stalled_o,
    output wire [4:0]  pc_o,
    output wire [5:0]  isr_cnt_o,
    output wire [5:0]  osr_cnt_o,
    output wire [15:0] instr_o,
    output wire [31:0] crc_o
);

  // ------------------------------------------------------------------ configuration fields
  wire [4:0] wrap_bottom   = cfg_execctrl[4:0];
  wire [4:0] wrap_top      = cfg_execctrl[9:5];
  wire [4:0] jmp_pin       = cfg_execctrl[14:10];
  wire       side_en       = cfg_execctrl[15];
  wire       side_pindir   = cfg_execctrl[16];
  wire       status_sel    = cfg_execctrl[17];
  wire [2:0] status_n      = cfg_execctrl[20:18];

  wire       autopush      = cfg_shiftctrl[0];
  wire       autopull      = cfg_shiftctrl[1];
  wire       in_right      = cfg_shiftctrl[2];
  wire       out_right     = cfg_shiftctrl[3];
  wire [4:0] push_thresh_f = cfg_shiftctrl[8:4];
  wire [4:0] pull_thresh_f = cfg_shiftctrl[13:9];
  wire [5:0] push_thr      = (push_thresh_f == 5'd0) ? 6'd32 : {1'b0, push_thresh_f};
  wire [5:0] pull_thr      = (pull_thresh_f == 5'd0) ? 6'd32 : {1'b0, pull_thresh_f};
  wire       crc_in        = cfg_shiftctrl[14];
  wire       crc_out       = cfg_shiftctrl[15];
  wire       crc_right     = cfg_shiftctrl[16];

  wire [4:0] out_base      = cfg_pinctrl[4:0];
  wire [4:0] set_base      = cfg_pinctrl[9:5];
  wire [4:0] sideset_base  = cfg_pinctrl[14:10];
  wire [4:0] in_base       = cfg_pinctrl[19:15];
  wire [5:0] out_count_f   = cfg_pinctrl[25:20];
  wire [2:0] set_count_f   = cfg_pinctrl[28:26];
  wire [2:0] sideset_cnt_f = cfg_pinctrl[31:29];
  wire [5:0] out_count     = (out_count_f > 6'd32) ? 6'd32 : out_count_f;
  wire [5:0] set_count     = (set_count_f > 3'd5) ? 6'd5 : {3'b0, set_count_f};
  wire [2:0] side_cnt      = (sideset_cnt_f > 3'd5) ? 3'd5 : sideset_cnt_f;

  wire [15:0] div_minus1   = (cfg_clkdiv == 16'd0) ? 16'd0 : cfg_clkdiv - 16'd1;

  // ------------------------------------------------------------------ helpers
  function automatic [31:0] low_mask(input [5:0] n);
    low_mask = 32'hFFFF_FFFF >> (6'd32 - n);
  endfunction

  function automatic [31:0] rotl(input [31:0] v, input [4:0] b);
    rotl = (v << b) | (v >> (6'd32 - {1'b0, b}));
  endfunction

  function automatic [31:0] rotr(input [31:0] v, input [4:0] b);
    rotr = (v >> b) | (v << (6'd32 - {1'b0, b}));
  endfunction

  function automatic [31:0] shift_in(input right, input [31:0] isr, input [5:0] n, input [31:0] v);
    if (right) shift_in = (isr >> n) | (v << (6'd32 - n));
    else       shift_in = (isr << n) | (v & low_mask(n));
  endfunction

  // returns {value, new_osr}
  function automatic [63:0] shift_out(input right, input [31:0] osr, input [5:0] n);
    if (right) shift_out = {osr & low_mask(n), osr >> n};
    else       shift_out = {osr >> (6'd32 - n), osr << n};
  endfunction

  function automatic [31:0] bit_reverse(input [31:0] v);
    integer k;
    begin
      for (k = 0; k < 32; k = k + 1) bit_reverse[k] = v[31 - k];
    end
  endfunction

  // crcStep: one step of the CRC register on input bit b
  function automatic [31:0] crc_step(input right, input [31:0] poly, input [31:0] s, input b);
    if (right) crc_step = (s >> 1) ^ ((s[0] ^ b) ? poly : 32'd0);
    else       crc_step = (s << 1) ^ ((s[31] ^ b) ? poly : 32'd0);
  endfunction

  function automatic [5:0] min32(input [6:0] v);
    min32 = (v > 7'd32) ? 6'd32 : v[5:0];
  endfunction

  // irqIndex uses bit 4 for `rel` and bits 2:0 for the flag. Ignore bit 3.
  function automatic [2:0] irq_index(input rel, input [2:0] idx);
    reg [1:0] lo;
    begin
      lo = idx[1:0] + SM_ID[1:0];
      irq_index = rel ? {idx[2], lo} : idx;
    end
  endfunction

  // ------------------------------------------------------------------ state
  reg [4:0]  pc;
  reg [31:0] x, y, isr, osr;
  reg [31:0] crc;
  reg [5:0]  isr_cnt, osr_cnt;
  reg [4:0]  delay;
  reg [15:0] exec_pending;
  reg        exec_valid;
  reg        host_exec;
  reg        irq_set_done;
  reg        stalled;
  reg [15:0] div_count;
  reg        f_txstall, f_txover, f_rxunder, f_rxstall;

  assign fdebug    = {f_txstall, f_txover, f_rxunder, f_rxstall};
  assign stalled_o = stalled;
  assign pc_o      = pc;
  assign isr_cnt_o = isr_cnt;
  assign osr_cnt_o = osr_cnt;
  assign imem_addr = pc;
  assign crc_o     = crc;

  // ------------------------------------------------------------------ FIFOs
  wire [31:0] tx_rdata;
  wire        tx_pop;
  wire        rx_push;
  wire [31:0] rx_wdata;
  wire        tx_full_w, tx_empty_w, rx_full_w, rx_empty_w;
  wire [2:0]  tx_level_w, rx_level_w;

  // The machine pops before the host pushes, including when the FIFO started full.
  wire host_push_ok = txf_we & (~tx_full_w | tx_pop);
  wire host_pop_ok  = rxf_re & ~rx_empty_w;

  corollary_fifo u_tx (
    .clk(clk), .rst_n(rst_n),
    .push(host_push_ok), .wdata(txf_wdata),
    .pop(tx_pop), .rdata(tx_rdata),
    .full(tx_full_w), .empty(tx_empty_w), .level(tx_level_w)
  );

  wire [31:0] rx_rdata;
  corollary_fifo u_rx (
    .clk(clk), .rst_n(rst_n),
    .push(rx_push), .wdata(rx_wdata),
    .pop(host_pop_ok), .rdata(rx_rdata),
    .full(rx_full_w), .empty(rx_empty_w), .level(rx_level_w)
  );

  assign tx_full   = tx_full_w;
  assign tx_empty  = tx_empty_w;
  assign rx_full   = rx_full_w;
  assign rx_empty  = rx_empty_w;
  assign tx_level  = tx_level_w;
  assign rx_level  = rx_level_w;
  assign rxf_rdata = rx_empty_w ? 32'd0 : rx_rdata;

  // the machine sees the RX FIFO after this cycle's host pop
  wire       rx_full_eff  = rx_full_w & ~host_pop_ok;
  wire [2:0] rx_level_eff = rx_level_w - {2'b0, host_pop_ok};

  // ------------------------------------------------------------------ fetch and decode
  wire        tick      = host_exec | (en & (div_count == 16'd0));
  wire        executing = tick & ~((delay != 5'd0) & ~host_exec);

  wire [15:0] word = exec_valid ? exec_pending : imem_data;
  assign instr_o = word;

  wire [2:0] opc  = word[15:13];
  wire [4:0] ds   = word[12:8];
  wire [2:0] f75  = word[7:5];
  wire [4:0] f40  = word[4:0];
  wire       b7   = word[7];
  wire       b6   = word[6];
  wire       b5   = word[5];
  wire [1:0] f65  = word[6:5];
  wire [1:0] f43  = word[4:3];
  wire [2:0] f20  = word[2:0];
  wire [5:0] n    = (f40 == 5'd0) ? 6'd32 : {1'b0, f40};

  // delay / side-set split
  wire [2:0] total      = side_en ? 3'd4 : 3'd5;
  wire [2:0] delay_bits = (total >= side_cnt) ? total - side_cnt : 3'd0;
  wire [4:0] delay_mask = (5'd1 << delay_bits) - 5'd1;   // all ones for 5 bits
  wire [4:0] side_mask  = (5'd1 << side_cnt) - 5'd1;
  wire [4:0] delay_val  = ds & delay_mask;
  wire [4:0] side_data  = (ds >> delay_bits) & side_mask;
  wire       side_enable = side_en ? ds[4] : (side_cnt != 3'd0);

  wire [31:0] in_pins = rotr(pins_in, in_base);

  wire autopull_refill = executing && !(opc == 3'd4 && b7) &&
                         autopull && osr_cnt >= pull_thr && !tx_empty_w;
  wire [2:0] tx_level_eff = tx_level_w - {2'b0, autopull_refill};
  wire [2:0]  status_lvl = status_sel ? rx_level_eff : tx_level_eff;
  wire [31:0] status_val = (status_lvl < status_n) ? 32'hFFFF_FFFF : 32'd0;

  // ------------------------------------------------------------------ execute
  reg [31:0] x_w, y_w, isr_w, osr_w, crc_w;
  reg [5:0]  isr_cnt_w, osr_cnt_w;
  reg [7:0]  irq_w;
  reg        stall;
  reg        jump_valid;
  reg [4:0]  jump_to;
  reg        exec_next_valid;
  reg [15:0] exec_next;
  reg        tx_pop_w, rx_push_w;
  reg [31:0] rx_wdata_w;
  reg        set_txstall, set_rxstall;
  reg        irq_set_done_w;
  reg        ss_en, wr_out, wr_dir, wr_is_set;

  reg [31:0] v;
  reg [31:0] isr_new;
  reg [5:0]  cnt_new;
  reg [63:0] so;
  reg [2:0]  k;
  reg        pol;
  reg        pin_lvl;
  reg [4:0]  pin_idx;
  reg        taken;
  reg        crc_fire, crc_bit;

  always @(*) begin
    x_w = x; y_w = y; isr_w = isr; osr_w = osr; crc_w = crc;
    isr_cnt_w = isr_cnt; osr_cnt_w = osr_cnt;
    irq_w = irq_i;
    ss_en = 1'b0; wr_out = 1'b0; wr_dir = 1'b0; wr_is_set = 1'b0;
    stall = 1'b0; jump_valid = 1'b0; jump_to = 5'd0;
    exec_next_valid = 1'b0; exec_next = 16'd0;
    tx_pop_w = 1'b0; rx_push_w = 1'b0; rx_wdata_w = 32'd0;
    set_txstall = 1'b0; set_rxstall = 1'b0;
    irq_set_done_w = irq_set_done;
    v = 32'd0; isr_new = 32'd0; cnt_new = 6'd0; so = 64'd0; k = 3'd0;
    pol = 1'b0; pin_lvl = 1'b0; pin_idx = 5'd0; taken = 1'b0;
    crc_fire = 1'b0; crc_bit = 1'b0;

    if (executing) begin
      // side-set (applied in the shared pin-write path below)
      ss_en = side_enable && (side_cnt != 3'd0);
      // background autopull
      if (autopull_refill) begin
        osr_w = tx_rdata; osr_cnt_w = 6'd0; tx_pop_w = 1'b1;
      end

      case (opc)
        3'd0: begin // jmp
          case (f75)
            3'd0: taken = 1'b1;
            3'd1: taken = (x == 32'd0);
            3'd2: begin taken = (x != 32'd0); x_w = x - 32'd1; end
            3'd3: taken = (y == 32'd0);
            3'd4: begin taken = (y != 32'd0); y_w = y - 32'd1; end
            3'd5: taken = (x != y);
            3'd6: taken = pins_in[jmp_pin];
            default: taken = (osr_cnt_w < pull_thr);
          endcase
          jump_valid = taken; jump_to = f40;
        end
        3'd1: begin // wait
          pol = b7;
          case (f65)
            2'd0: begin pin_lvl = pins_in[f40]; stall = (pin_lvl != pol); end
            2'd1: begin pin_idx = in_base + f40; pin_lvl = pins_in[pin_idx]; stall = (pin_lvl != pol); end
            2'd2: begin
              k = irq_index(f40[4], f40[2:0]);
              if (irq_w[k] != pol) stall = 1'b1;
              else if (pol) irq_w[k] = 1'b0;
            end
            default: ;
          endcase
        end
        3'd2: begin // in
          case (f75)
            3'd0: v = in_pins;
            3'd1: v = x;
            3'd2: v = y;
            3'd6: v = isr;
            3'd7: v = osr_w;
            default: v = 32'd0;
          endcase
          isr_new = shift_in(in_right, isr, n, v);
          cnt_new = min32({1'b0, isr_cnt} + {1'b0, n});
          if (autopush && cnt_new >= push_thr) begin
            if (rx_full_eff) begin stall = 1'b1; set_rxstall = 1'b1; end
            else begin rx_push_w = 1'b1; rx_wdata_w = isr_new; isr_w = 32'd0; isr_cnt_w = 6'd0; end
          end else begin
            isr_w = isr_new; isr_cnt_w = cnt_new;
          end
          // crcFeed: a completed one bit `in` clocks its bit into the CRC
          crc_fire = !stall && crc_in && n == 6'd1; crc_bit = v[0];
        end
        3'd3: begin // out
          if (autopull && osr_cnt_w >= pull_thr) begin stall = 1'b1; set_txstall = 1'b1; end
          else begin
            so = shift_out(out_right, osr_w, n);
            v = so[63:32]; osr_w = so[31:0];
            osr_cnt_w = min32({1'b0, osr_cnt_w} + {1'b0, n});
            // crcFeed: a one bit `out` clocks the bit it shifts out into the CRC
            crc_fire = crc_out && n == 6'd1; crc_bit = v[0];
            case (f75)
              3'd0: wr_out = 1'b1;
              3'd1: x_w = v;
              3'd2: y_w = v;
              3'd3: ;
              3'd4: wr_dir = 1'b1;
              3'd5: begin jump_valid = 1'b1; jump_to = v[4:0]; end
              3'd6: begin isr_w = v; isr_cnt_w = n; end
              default: begin exec_next_valid = 1'b1; exec_next = v[15:0]; end
            endcase
          end
        end
        3'd4: begin // push / pull
          if (!b7) begin
            if (b6 && isr_cnt < push_thr) ;
            else if (rx_full_eff) begin
              if (b5) begin stall = 1'b1; set_rxstall = 1'b1; end
              else begin isr_w = 32'd0; isr_cnt_w = 6'd0; set_rxstall = 1'b1; end
            end else begin
              rx_push_w = 1'b1; rx_wdata_w = isr; isr_w = 32'd0; isr_cnt_w = 6'd0;
            end
          end else begin
            if ((b6 || autopull) && osr_cnt < pull_thr) ;
            else if (tx_empty_w) begin
              if (b5) begin stall = 1'b1; set_txstall = 1'b1; end
              else begin osr_w = x; osr_cnt_w = 6'd0; end
            end else begin
              osr_w = tx_rdata; osr_cnt_w = 6'd0; tx_pop_w = 1'b1;
            end
          end
        end
        3'd5: begin // mov
          case (f20)
            3'd0: v = in_pins;
            3'd1: v = x;
            3'd2: v = y;
            3'd4: v = crc;
            3'd5: v = status_val;
            3'd6: v = isr;
            3'd7: v = osr_w;
            default: v = 32'd0;
          endcase
          case (f43)
            2'd1: v = ~v;
            2'd2: v = bit_reverse(v);
            default: ;
          endcase
          case (f75)
            3'd0: wr_out = 1'b1;
            3'd1: x_w = v;
            3'd2: y_w = v;
            3'd3: crc_w = v;
            3'd4: begin exec_next_valid = 1'b1; exec_next = v[15:0]; end
            3'd5: begin jump_valid = 1'b1; jump_to = v[4:0]; end
            3'd6: begin isr_w = v; isr_cnt_w = 6'd0; end
            default: begin osr_w = v; osr_cnt_w = 6'd0; end
          endcase
        end
        3'd6: begin // irq
          k = irq_index(f40[4], f40[2:0]);
          if (b6) irq_w[k] = 1'b0;
          else if (b5) begin
            if (irq_set_done) begin
              if (irq_w[k]) stall = 1'b1;
            end else begin
              irq_set_done_w = 1'b1; irq_w[k] = 1'b1; stall = 1'b1;
            end
          end else irq_w[k] = 1'b1;
        end
        default: begin // set
          v = {27'd0, f40};
          case (f75)
            3'd0: begin wr_out = 1'b1; wr_is_set = 1'b1; end
            3'd1: x_w = v;
            3'd2: y_w = v;
            3'd4: begin wr_dir = 1'b1; wr_is_set = 1'b1; end
            default: ;
          endcase
        end
      endcase
      // one CRC step per cycle, shared by `in` and `out`
      if (crc_fire) crc_w = crc_step(crc_right, cfg_crcpoly, crc, crc_bit);
    end
  end

  // ---------------------------------------------------------------- shared pin-write path
  // One rotate-and-mask for the side-set and one for the instruction's pin group write; the
  // instruction lands first, then side-set takes priority, as in `SM.tick`.
  wire [31:0] ss_mask = rotl(low_mask({3'b0, side_cnt}), sideset_base);
  wire [31:0] ss_val  = rotl({27'd0, side_data}, sideset_base);
  wire [4:0]  wr_base  = wr_is_set ? set_base : out_base;
  wire [5:0]  wr_count = wr_is_set ? set_count : out_count;
  wire [31:0] wr_mask = rotl(low_mask(wr_count), wr_base);
  wire [31:0] wr_val  = rotl(v, wr_base);

  wire [31:0] p_out1 = wr_out ? ((pins_out_i & ~wr_mask) | (wr_val & wr_mask)) : pins_out_i;
  wire [31:0] p_dir1 = wr_dir ? ((pins_dir_i & ~wr_mask) | (wr_val & wr_mask)) : pins_dir_i;
  wire [31:0] p_out2 = (ss_en & ~side_pindir) ? ((p_out1 & ~ss_mask) | (ss_val & ss_mask)) : p_out1;
  wire [31:0] p_dir2 = (ss_en &  side_pindir) ? ((p_dir1 & ~ss_mask) | (ss_val & ss_mask)) : p_dir1;

  assign pins_out_o = p_out2;
  assign pins_dir_o = p_dir2;
  assign irq_o      = irq_w;
  assign tx_pop     = tx_pop_w;
  assign rx_push    = rx_push_w;
  assign rx_wdata   = rx_wdata_w;

  // ------------------------------------------------------------------ program counter
  wire [4:0] pc_seq  = (pc == wrap_top) ? wrap_bottom : pc + 5'd1;
  wire [4:0] pc_next = jump_valid ? jump_to : (exec_valid ? pc : pc_seq);

  // ------------------------------------------------------------------ commit
  always @(posedge clk or negedge rst_n) begin
    if (!rst_n) begin
      pc <= 5'd0; x <= 32'd0; y <= 32'd0; isr <= 32'd0; osr <= 32'd0; crc <= 32'd0;
      isr_cnt <= 6'd0; osr_cnt <= 6'd32; delay <= 5'd0;
      exec_pending <= 16'd0; exec_valid <= 1'b0; host_exec <= 1'b0;
      irq_set_done <= 1'b0; stalled <= 1'b0; div_count <= 16'd0;
      f_txstall <= 1'b0; f_txover <= 1'b0; f_rxunder <= 1'b0; f_rxstall <= 1'b0;
    end else begin
      // divider
      if (en) div_count <= (div_count == 16'd0) ? div_minus1 : div_count - 16'd1;

      if (tick) begin
        if (!executing) begin
          delay <= delay - 5'd1;
        end else if (stall) begin
          x <= x_w; y <= y_w; isr <= isr_w; osr <= osr_w; crc <= crc_w;
          isr_cnt <= isr_cnt_w; osr_cnt <= osr_cnt_w;
          irq_set_done <= irq_set_done_w;
          stalled <= 1'b1;
        end else begin
          x <= x_w; y <= y_w; isr <= isr_w; osr <= osr_w; crc <= crc_w;
          isr_cnt <= isr_cnt_w; osr_cnt <= osr_cnt_w;
          pc <= pc_next;
          delay <= (host_exec | exec_next_valid) ? 5'd0 : delay_val;
          exec_pending <= exec_next; exec_valid <= exec_next_valid;
          host_exec <= 1'b0;
          irq_set_done <= 1'b0;
          stalled <= 1'b0;
        end
      end

      // debug flags: set by events this cycle, cleared by the host
      f_txstall <= (f_txstall | (executing & set_txstall)) & ~fdebug_clr[3];
      f_txover  <= (f_txover  | (txf_we & ~host_push_ok))  & ~fdebug_clr[2];
      f_rxunder <= (f_rxunder | (rxf_re & rx_empty_w))     & ~fdebug_clr[1];
      f_rxstall <= (f_rxstall | (executing & set_rxstall)) & ~fdebug_clr[0];

      // host writes commit after the machine's own update
      if (restart) begin
        isr <= 32'd0; osr <= 32'd0; isr_cnt <= 6'd0; osr_cnt <= 6'd32; delay <= 5'd0;
        exec_valid <= 1'b0; host_exec <= 1'b0; irq_set_done <= 1'b0; stalled <= 1'b0;
        x <= 32'd0; y <= 32'd0; crc <= 32'd0;
      end
      if (clkdiv_restart) div_count <= 16'd0;
      if (host_pc_we) pc <= host_pc_data;
      if (host_crc_we) crc <= host_crc_data;
      if (host_exec_we) begin
        exec_pending <= host_exec_data; exec_valid <= 1'b1; host_exec <= 1'b1;
      end
    end
  end

endmodule

`default_nettype wire
