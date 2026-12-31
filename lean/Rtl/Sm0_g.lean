import Rtl.SpecSimp
import Rtl.Sm0
set_option linter.all false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-!
# State machine 0: the netlist does what the specification says

`Rtl.Sm0` is the netlist of state machine 0, as Yosys makes it from the Verilog. `Rtl.Spec` says in
readable definitions what a state machine does in one clock. Each theorem here is about one register
or one output, and says that the two agree whatever the inputs and the registers hold. Its proof has
the nets on which the register or output depends as hypotheses. The rest is up to `bv_decide`, which
asks a SAT solver and checks the answer in Lean.

Written by `tools/rtl/mkeq.py`.
-/

namespace Rtl.Sm0Eq
open Rtl.Sm

/-- The output `pins_out_o`, which depends on 147 nets. -/
theorem out_pins_out_o (i : In) (r : Regs) : Rtl.Sm0.out_pins_out_o i r = Spec.outPinsOut 0#2 i r := by
  show (Rtl.Sm0.w_p_out2 i r) = _
  simp only [rtl_spec]
  have h0 := Rtl.Sm0.w_instr_o.eq_1 i r
  have h1 := Rtl.Sm0.n529.eq_1 i r
  have h2 := Rtl.Sm0.w_n.eq_1 i r
  have h3 := Rtl.Sm0.n520.eq_1 i r
  have h4 := Rtl.Sm0.n521.eq_1 i r
  have h5 := Rtl.Sm0.w_tick.eq_1 i r
  have h6 := Rtl.Sm0.n523.eq_1 i r
  have h7 := Rtl.Sm0.n524.eq_1 i r
  have h8 := Rtl.Sm0.n525.eq_1 i r
  have h9 := Rtl.Sm0.n526.eq_1 i r
  have h10 := Rtl.Sm0.w_executing.eq_1 i r
  have h11 := Rtl.Sm0.n39330.eq_1 i r
  have h12 := Rtl.Sm0.n545.eq_1 i r
  have h13 := Rtl.Sm0.n546.eq_1 i r
  have h14 := Rtl.Sm0.n547.eq_1 i r
  have h15 := Rtl.Sm0.n548.eq_1 i r
  have h16 := Rtl.Sm0.n500.eq_1 i r
  have h17 := Rtl.Sm0.w_pull_thr.eq_1 i r
  have h18 := Rtl.Sm0.n549.eq_1 i r
  have h19 := Rtl.Sm0.n550.eq_1 i r
  have h20 := Rtl.Sm0.n551.eq_1 i r
  have h21 := Rtl.Sm0.w_autopull_refill.eq_1 i r
  have h22 := Rtl.Sm0.n4031.eq_1 i r
  have h23 := Rtl.Sm0.n4033.eq_1 i r
  have h24 := Rtl.Sm0.n4037.eq_1 i r
  have h25 := Rtl.Sm0.n4039.eq_1 i r
  have h26 := Rtl.Sm0.n859.eq_1 i r
  have h27 := Rtl.Sm0.n860.eq_1 i r
  have h28 := Rtl.Sm0.n861.eq_1 i r
  have h29 := Rtl.Sm0.w_in_pins.eq_1 i r
  have h30 := Rtl.Sm0.n31220.eq_1 i r
  have h31 := Rtl.Sm0.n24970.eq_1 i r
  have h32 := Rtl.Sm0.n25160.eq_1 i r
  have h33 := Rtl.Sm0.n25360.eq_1 i r
  have h34 := Rtl.Sm0.n24350.eq_1 i r
  have h35 := Rtl.Sm0.n3121.eq_1 i r
  have h36 := Rtl.Sm0.n30070.eq_1 i r
  have h37 := Rtl.Sm0.n3127.eq_1 i r
  have h38 := Rtl.Sm0.n3129.eq_1 i r
  have h39 := Rtl.Sm0.n702.eq_1 i r
  have h40 := Rtl.Sm0.n706.eq_1 i r
  have h41 := Rtl.Sm0.n735.eq_1 i r
  have h42 := Rtl.Sm0.n514.eq_1 i r
  have h43 := Rtl.Sm0.w_host_pop_ok.eq_1 i r
  have h44 := Rtl.Sm0.w_total.eq_1 i r
  have h45 := Rtl.Sm0.n506.eq_1 i r
  have h46 := Rtl.Sm0.w_side_cnt.eq_1 i r
  have h47 := Rtl.Sm0.n533.eq_1 i r
  have h48 := Rtl.Sm0.n532.eq_1 i r
  have h49 := Rtl.Sm0.w_delay_bits.eq_1 i r
  have h50 := Rtl.Sm0.n540.eq_1 i r
  have h51 := Rtl.Sm0.n537.eq_1 i r
  have h52 := Rtl.Sm0.w_side_mask.eq_1 i r
  have h53 := Rtl.Sm0.w_side_data.eq_1 i r
  have h54 := Rtl.Sm0.n502.eq_1 i r
  have h55 := Rtl.Sm0.w_out_count.eq_1 i r
  have h56 := Rtl.Sm0.n504.eq_1 i r
  have h57 := Rtl.Sm0.w_set_count.eq_1 i r
  have h58 := Rtl.Sm0.n24310.eq_1 i r
  have h59 := Rtl.Sm0.n4578.eq_1 i r
  have h60 := Rtl.Sm0.n958.eq_1 i r
  have h61 := Rtl.Sm0.n38980.eq_1 i r
  have h62 := Rtl.Sm0.n38870.eq_1 i r
  have h63 := Rtl.Sm0.n39160.eq_1 i r
  have h64 := Rtl.Sm0.n38910.eq_1 i r
  have h65 := Rtl.Sm0.n38920.eq_1 i r
  have h66 := Rtl.Sm0.n4570.eq_1 i r
  have h67 := Rtl.Sm0.n962.eq_1 i r
  have h68 := Rtl.Sm0.n3861.eq_1 i r
  have h69 := Rtl.Sm0.w_wr_is_set.eq_1 i r
  have h70 := Rtl.Sm0.w_wr_count.eq_1 i r
  have h71 := Rtl.Sm0.n891.eq_1 i r
  have h72 := Rtl.Sm0.w_low_mask_func_corollary_sm_sv_447_488_result.eq_1 i r
  have h73 := Rtl.Sm0.w_wr_base.eq_1 i r
  have h74 := Rtl.Sm0.n898.eq_1 i r
  have h75 := Rtl.Sm0.n899.eq_1 i r
  have h76 := Rtl.Sm0.n900.eq_1 i r
  have h77 := Rtl.Sm0.w_wr_mask.eq_1 i r
  have h78 := Rtl.Sm0.n800.eq_1 i r
  have h79 := Rtl.Sm0.n801.eq_1 i r
  have h80 := Rtl.Sm0.w_tx_level_eff.eq_1 i r
  have h81 := Rtl.Sm0.w_rx_level_eff.eq_1 i r
  have h82 := Rtl.Sm0.w_status_lvl.eq_1 i r
  have h83 := Rtl.Sm0.n555.eq_1 i r
  have h84 := Rtl.Sm0.w_status_val.eq_1 i r
  have h85 := Rtl.Sm0.n17420.eq_1 i r
  have h86 := Rtl.Sm0.n17430.eq_1 i r
  have h87 := Rtl.Sm0.n17440.eq_1 i r
  have h88 := Rtl.Sm0.n17450.eq_1 i r
  have h89 := Rtl.Sm0.n17460.eq_1 i r
  have h90 := Rtl.Sm0.n17470.eq_1 i r
  have h91 := Rtl.Sm0.n17480.eq_1 i r
  have h92 := Rtl.Sm0.n1741.eq_1 i r
  have h93 := Rtl.Sm0.n1749.eq_1 i r
  have h94 := Rtl.Sm0.n1751.eq_1 i r
  have h95 := Rtl.Sm0.n753.eq_1 i r
  have h96 := Rtl.Sm0.n17310.eq_1 i r
  have h97 := Rtl.Sm0.n17320.eq_1 i r
  have h98 := Rtl.Sm0.n1730.eq_1 i r
  have h99 := Rtl.Sm0.n1733.eq_1 i r
  have h100 := Rtl.Sm0.n736.eq_1 i r
  have h101 := Rtl.Sm0.n738.eq_1 i r
  have h102 := Rtl.Sm0.n734.eq_1 i r
  have h103 := Rtl.Sm0.n2550.eq_1 i r
  have h104 := Rtl.Sm0.n2555.eq_1 i r
  have h105 := Rtl.Sm0.n719.eq_1 i r
  have h106 := Rtl.Sm0.n720.eq_1 i r
  have h107 := Rtl.Sm0.n2751.eq_1 i r
  have h108 := Rtl.Sm0.n2753.eq_1 i r
  have h109 := Rtl.Sm0.n4554.eq_1 i r
  have h110 := Rtl.Sm0.n3849.eq_1 i r
  have h111 := Rtl.Sm0.w_v.eq_1 i r
  have h112 := Rtl.Sm0.n907.eq_1 i r
  have h113 := Rtl.Sm0.n909.eq_1 i r
  have h114 := Rtl.Sm0.w_wr_val.eq_1 i r
  have h115 := Rtl.Sm0.n802.eq_1 i r
  have h116 := Rtl.Sm0.n542.eq_1 i r
  have h117 := Rtl.Sm0.w_side_enable.eq_1 i r
  have h118 := Rtl.Sm0.n633.eq_1 i r
  have h119 := Rtl.Sm0.w_ss_en.eq_1 i r
  have h120 := Rtl.Sm0.n810.eq_1 i r
  have h121 := Rtl.Sm0.n811.eq_1 i r
  have h122 := Rtl.Sm0.n803.eq_1 i r
  have h123 := Rtl.Sm0.n2375.eq_1 i r
  have h124 := Rtl.Sm0.n980.eq_1 i r
  have h125 := Rtl.Sm0.n1242.eq_1 i r
  have h126 := Rtl.Sm0.n2380.eq_1 i r
  have h127 := Rtl.Sm0.n2775.eq_1 i r
  have h128 := Rtl.Sm0.n2777.eq_1 i r
  have h129 := Rtl.Sm0.n4548.eq_1 i r
  have h130 := Rtl.Sm0.n3885.eq_1 i r
  have h131 := Rtl.Sm0.w_wr_out.eq_1 i r
  have h132 := Rtl.Sm0.w_p_out1.eq_1 i r
  have h133 := Rtl.Sm0.n867.eq_1 i r
  have h134 := Rtl.Sm0.w_low_mask_func_corollary_sm_sv_443_485_result.eq_1 i r
  have h135 := Rtl.Sm0.n874.eq_1 i r
  have h136 := Rtl.Sm0.n875.eq_1 i r
  have h137 := Rtl.Sm0.n876.eq_1 i r
  have h138 := Rtl.Sm0.w_ss_mask.eq_1 i r
  have h139 := Rtl.Sm0.n812.eq_1 i r
  have h140 := Rtl.Sm0.n813.eq_1 i r
  have h141 := Rtl.Sm0.n883.eq_1 i r
  have h142 := Rtl.Sm0.n885.eq_1 i r
  have h143 := Rtl.Sm0.w_ss_val.eq_1 i r
  have h144 := Rtl.Sm0.n814.eq_1 i r
  have h145 := Rtl.Sm0.n815.eq_1 i r
  have h146 := Rtl.Sm0.w_p_out2.eq_1 i r
  bv_decide (config := { timeout := 600 })

/-- The output `pins_dir_o`, which depends on 145 nets. -/
theorem out_pins_dir_o (i : In) (r : Regs) : Rtl.Sm0.out_pins_dir_o i r = Spec.outPinsDir 0#2 i r := by
  show (Rtl.Sm0.w_p_dir2 i r) = _
  simp only [rtl_spec]
  have h0 := Rtl.Sm0.w_instr_o.eq_1 i r
  have h1 := Rtl.Sm0.n529.eq_1 i r
  have h2 := Rtl.Sm0.w_n.eq_1 i r
  have h3 := Rtl.Sm0.n520.eq_1 i r
  have h4 := Rtl.Sm0.n521.eq_1 i r
  have h5 := Rtl.Sm0.w_tick.eq_1 i r
  have h6 := Rtl.Sm0.n523.eq_1 i r
  have h7 := Rtl.Sm0.n524.eq_1 i r
  have h8 := Rtl.Sm0.n525.eq_1 i r
  have h9 := Rtl.Sm0.n526.eq_1 i r
  have h10 := Rtl.Sm0.w_executing.eq_1 i r
  have h11 := Rtl.Sm0.n39330.eq_1 i r
  have h12 := Rtl.Sm0.n545.eq_1 i r
  have h13 := Rtl.Sm0.n546.eq_1 i r
  have h14 := Rtl.Sm0.n547.eq_1 i r
  have h15 := Rtl.Sm0.n548.eq_1 i r
  have h16 := Rtl.Sm0.n500.eq_1 i r
  have h17 := Rtl.Sm0.w_pull_thr.eq_1 i r
  have h18 := Rtl.Sm0.n549.eq_1 i r
  have h19 := Rtl.Sm0.n550.eq_1 i r
  have h20 := Rtl.Sm0.n551.eq_1 i r
  have h21 := Rtl.Sm0.w_autopull_refill.eq_1 i r
  have h22 := Rtl.Sm0.n4031.eq_1 i r
  have h23 := Rtl.Sm0.n4033.eq_1 i r
  have h24 := Rtl.Sm0.n4037.eq_1 i r
  have h25 := Rtl.Sm0.n4039.eq_1 i r
  have h26 := Rtl.Sm0.n859.eq_1 i r
  have h27 := Rtl.Sm0.n860.eq_1 i r
  have h28 := Rtl.Sm0.n861.eq_1 i r
  have h29 := Rtl.Sm0.w_in_pins.eq_1 i r
  have h30 := Rtl.Sm0.n31220.eq_1 i r
  have h31 := Rtl.Sm0.n24970.eq_1 i r
  have h32 := Rtl.Sm0.n25160.eq_1 i r
  have h33 := Rtl.Sm0.n25360.eq_1 i r
  have h34 := Rtl.Sm0.n24350.eq_1 i r
  have h35 := Rtl.Sm0.n3121.eq_1 i r
  have h36 := Rtl.Sm0.n30070.eq_1 i r
  have h37 := Rtl.Sm0.n3127.eq_1 i r
  have h38 := Rtl.Sm0.n3129.eq_1 i r
  have h39 := Rtl.Sm0.n702.eq_1 i r
  have h40 := Rtl.Sm0.n706.eq_1 i r
  have h41 := Rtl.Sm0.n735.eq_1 i r
  have h42 := Rtl.Sm0.n514.eq_1 i r
  have h43 := Rtl.Sm0.w_host_pop_ok.eq_1 i r
  have h44 := Rtl.Sm0.w_total.eq_1 i r
  have h45 := Rtl.Sm0.n506.eq_1 i r
  have h46 := Rtl.Sm0.w_side_cnt.eq_1 i r
  have h47 := Rtl.Sm0.n533.eq_1 i r
  have h48 := Rtl.Sm0.n532.eq_1 i r
  have h49 := Rtl.Sm0.w_delay_bits.eq_1 i r
  have h50 := Rtl.Sm0.n540.eq_1 i r
  have h51 := Rtl.Sm0.n537.eq_1 i r
  have h52 := Rtl.Sm0.w_side_mask.eq_1 i r
  have h53 := Rtl.Sm0.w_side_data.eq_1 i r
  have h54 := Rtl.Sm0.n502.eq_1 i r
  have h55 := Rtl.Sm0.w_out_count.eq_1 i r
  have h56 := Rtl.Sm0.n504.eq_1 i r
  have h57 := Rtl.Sm0.w_set_count.eq_1 i r
  have h58 := Rtl.Sm0.n24310.eq_1 i r
  have h59 := Rtl.Sm0.n4578.eq_1 i r
  have h60 := Rtl.Sm0.n958.eq_1 i r
  have h61 := Rtl.Sm0.n38980.eq_1 i r
  have h62 := Rtl.Sm0.n38870.eq_1 i r
  have h63 := Rtl.Sm0.n39160.eq_1 i r
  have h64 := Rtl.Sm0.n38910.eq_1 i r
  have h65 := Rtl.Sm0.n38920.eq_1 i r
  have h66 := Rtl.Sm0.n4570.eq_1 i r
  have h67 := Rtl.Sm0.n962.eq_1 i r
  have h68 := Rtl.Sm0.n3861.eq_1 i r
  have h69 := Rtl.Sm0.w_wr_is_set.eq_1 i r
  have h70 := Rtl.Sm0.w_wr_count.eq_1 i r
  have h71 := Rtl.Sm0.n891.eq_1 i r
  have h72 := Rtl.Sm0.w_low_mask_func_corollary_sm_sv_447_488_result.eq_1 i r
  have h73 := Rtl.Sm0.w_wr_base.eq_1 i r
  have h74 := Rtl.Sm0.n898.eq_1 i r
  have h75 := Rtl.Sm0.n899.eq_1 i r
  have h76 := Rtl.Sm0.n900.eq_1 i r
  have h77 := Rtl.Sm0.w_wr_mask.eq_1 i r
  have h78 := Rtl.Sm0.n800.eq_1 i r
  have h79 := Rtl.Sm0.w_tx_level_eff.eq_1 i r
  have h80 := Rtl.Sm0.w_rx_level_eff.eq_1 i r
  have h81 := Rtl.Sm0.w_status_lvl.eq_1 i r
  have h82 := Rtl.Sm0.n555.eq_1 i r
  have h83 := Rtl.Sm0.w_status_val.eq_1 i r
  have h84 := Rtl.Sm0.n17420.eq_1 i r
  have h85 := Rtl.Sm0.n17430.eq_1 i r
  have h86 := Rtl.Sm0.n17440.eq_1 i r
  have h87 := Rtl.Sm0.n17450.eq_1 i r
  have h88 := Rtl.Sm0.n17460.eq_1 i r
  have h89 := Rtl.Sm0.n17470.eq_1 i r
  have h90 := Rtl.Sm0.n17480.eq_1 i r
  have h91 := Rtl.Sm0.n1741.eq_1 i r
  have h92 := Rtl.Sm0.n1749.eq_1 i r
  have h93 := Rtl.Sm0.n1751.eq_1 i r
  have h94 := Rtl.Sm0.n753.eq_1 i r
  have h95 := Rtl.Sm0.n17310.eq_1 i r
  have h96 := Rtl.Sm0.n17320.eq_1 i r
  have h97 := Rtl.Sm0.n1730.eq_1 i r
  have h98 := Rtl.Sm0.n1733.eq_1 i r
  have h99 := Rtl.Sm0.n736.eq_1 i r
  have h100 := Rtl.Sm0.n738.eq_1 i r
  have h101 := Rtl.Sm0.n734.eq_1 i r
  have h102 := Rtl.Sm0.n2550.eq_1 i r
  have h103 := Rtl.Sm0.n2555.eq_1 i r
  have h104 := Rtl.Sm0.n719.eq_1 i r
  have h105 := Rtl.Sm0.n720.eq_1 i r
  have h106 := Rtl.Sm0.n2751.eq_1 i r
  have h107 := Rtl.Sm0.n2753.eq_1 i r
  have h108 := Rtl.Sm0.n4554.eq_1 i r
  have h109 := Rtl.Sm0.n3849.eq_1 i r
  have h110 := Rtl.Sm0.w_v.eq_1 i r
  have h111 := Rtl.Sm0.n907.eq_1 i r
  have h112 := Rtl.Sm0.n909.eq_1 i r
  have h113 := Rtl.Sm0.w_wr_val.eq_1 i r
  have h114 := Rtl.Sm0.n802.eq_1 i r
  have h115 := Rtl.Sm0.n806.eq_1 i r
  have h116 := Rtl.Sm0.n542.eq_1 i r
  have h117 := Rtl.Sm0.w_side_enable.eq_1 i r
  have h118 := Rtl.Sm0.n633.eq_1 i r
  have h119 := Rtl.Sm0.w_ss_en.eq_1 i r
  have h120 := Rtl.Sm0.n867.eq_1 i r
  have h121 := Rtl.Sm0.w_low_mask_func_corollary_sm_sv_443_485_result.eq_1 i r
  have h122 := Rtl.Sm0.n874.eq_1 i r
  have h123 := Rtl.Sm0.n875.eq_1 i r
  have h124 := Rtl.Sm0.n876.eq_1 i r
  have h125 := Rtl.Sm0.w_ss_mask.eq_1 i r
  have h126 := Rtl.Sm0.n812.eq_1 i r
  have h127 := Rtl.Sm0.n883.eq_1 i r
  have h128 := Rtl.Sm0.n885.eq_1 i r
  have h129 := Rtl.Sm0.w_ss_val.eq_1 i r
  have h130 := Rtl.Sm0.n814.eq_1 i r
  have h131 := Rtl.Sm0.n817.eq_1 i r
  have h132 := Rtl.Sm0.n808.eq_1 i r
  have h133 := Rtl.Sm0.n2392.eq_1 i r
  have h134 := Rtl.Sm0.n995.eq_1 i r
  have h135 := Rtl.Sm0.n2397.eq_1 i r
  have h136 := Rtl.Sm0.n2763.eq_1 i r
  have h137 := Rtl.Sm0.n2765.eq_1 i r
  have h138 := Rtl.Sm0.n4550.eq_1 i r
  have h139 := Rtl.Sm0.n3873.eq_1 i r
  have h140 := Rtl.Sm0.w_wr_dir.eq_1 i r
  have h141 := Rtl.Sm0.w_p_dir1.eq_1 i r
  have h142 := Rtl.Sm0.n819.eq_1 i r
  have h143 := Rtl.Sm0.n821.eq_1 i r
  have h144 := Rtl.Sm0.w_p_dir2.eq_1 i r
  bv_decide (config := { timeout := 600 })

end Rtl.Sm0Eq
