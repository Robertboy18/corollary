import Rtl.SpecSimp
import Rtl.Sm2
set_option linter.all false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-!
# State machine 2: the netlist does what the specification says

`Rtl.Sm2` is the netlist of state machine 2, as Yosys makes it from the Verilog. `Rtl.Spec` says in
readable definitions what a state machine does in one clock. Each theorem here is about one register
or one output, and says that the two agree whatever the inputs and the registers hold. Its proof has
the nets on which the register or output depends as hypotheses. The rest is up to `bv_decide`, which
asks a SAT solver and checks the answer in Lean.

Written by `tools/rtl/mkeq.py`.
-/

namespace Rtl.Sm2Eq
open Rtl.Sm

/-- The register `x` after a clock, which depends on 87 nets. -/
theorem x (i : In) (r : Regs) : (Rtl.Sm2.next i r).x = (Spec.next 2#2 i r).x := by
  show (Rtl.Sm2.n4385 i r) = _
  dsimp only [Spec.next]
  simp only [rtl_spec]
  have h0 := Rtl.Sm2.w_instr_o.eq_1 i r
  have h1 := Rtl.Sm2.n529.eq_1 i r
  have h2 := Rtl.Sm2.w_n.eq_1 i r
  have h3 := Rtl.Sm2.n520.eq_1 i r
  have h4 := Rtl.Sm2.n521.eq_1 i r
  have h5 := Rtl.Sm2.w_tick.eq_1 i r
  have h6 := Rtl.Sm2.n523.eq_1 i r
  have h7 := Rtl.Sm2.n524.eq_1 i r
  have h8 := Rtl.Sm2.n525.eq_1 i r
  have h9 := Rtl.Sm2.n526.eq_1 i r
  have h10 := Rtl.Sm2.w_executing.eq_1 i r
  have h11 := Rtl.Sm2.n39330.eq_1 i r
  have h12 := Rtl.Sm2.n545.eq_1 i r
  have h13 := Rtl.Sm2.n546.eq_1 i r
  have h14 := Rtl.Sm2.n547.eq_1 i r
  have h15 := Rtl.Sm2.n548.eq_1 i r
  have h16 := Rtl.Sm2.n500.eq_1 i r
  have h17 := Rtl.Sm2.w_pull_thr.eq_1 i r
  have h18 := Rtl.Sm2.n549.eq_1 i r
  have h19 := Rtl.Sm2.n550.eq_1 i r
  have h20 := Rtl.Sm2.n551.eq_1 i r
  have h21 := Rtl.Sm2.w_autopull_refill.eq_1 i r
  have h22 := Rtl.Sm2.n4031.eq_1 i r
  have h23 := Rtl.Sm2.n4033.eq_1 i r
  have h24 := Rtl.Sm2.n4037.eq_1 i r
  have h25 := Rtl.Sm2.n4039.eq_1 i r
  have h26 := Rtl.Sm2.n859.eq_1 i r
  have h27 := Rtl.Sm2.n860.eq_1 i r
  have h28 := Rtl.Sm2.n861.eq_1 i r
  have h29 := Rtl.Sm2.w_in_pins.eq_1 i r
  have h30 := Rtl.Sm2.n25160.eq_1 i r
  have h31 := Rtl.Sm2.n25360.eq_1 i r
  have h32 := Rtl.Sm2.n30070.eq_1 i r
  have h33 := Rtl.Sm2.n702.eq_1 i r
  have h34 := Rtl.Sm2.n706.eq_1 i r
  have h35 := Rtl.Sm2.n735.eq_1 i r
  have h36 := Rtl.Sm2.n514.eq_1 i r
  have h37 := Rtl.Sm2.w_host_pop_ok.eq_1 i r
  have h38 := Rtl.Sm2.n38980.eq_1 i r
  have h39 := Rtl.Sm2.n38870.eq_1 i r
  have h40 := Rtl.Sm2.n39160.eq_1 i r
  have h41 := Rtl.Sm2.n38910.eq_1 i r
  have h42 := Rtl.Sm2.n38920.eq_1 i r
  have h43 := Rtl.Sm2.n4570.eq_1 i r
  have h44 := Rtl.Sm2.w_tx_level_eff.eq_1 i r
  have h45 := Rtl.Sm2.w_rx_level_eff.eq_1 i r
  have h46 := Rtl.Sm2.w_status_lvl.eq_1 i r
  have h47 := Rtl.Sm2.n555.eq_1 i r
  have h48 := Rtl.Sm2.w_status_val.eq_1 i r
  have h49 := Rtl.Sm2.n17420.eq_1 i r
  have h50 := Rtl.Sm2.n17430.eq_1 i r
  have h51 := Rtl.Sm2.n17440.eq_1 i r
  have h52 := Rtl.Sm2.n17450.eq_1 i r
  have h53 := Rtl.Sm2.n17460.eq_1 i r
  have h54 := Rtl.Sm2.n17470.eq_1 i r
  have h55 := Rtl.Sm2.n17480.eq_1 i r
  have h56 := Rtl.Sm2.n1741.eq_1 i r
  have h57 := Rtl.Sm2.n1749.eq_1 i r
  have h58 := Rtl.Sm2.n1751.eq_1 i r
  have h59 := Rtl.Sm2.n753.eq_1 i r
  have h60 := Rtl.Sm2.n17310.eq_1 i r
  have h61 := Rtl.Sm2.n17320.eq_1 i r
  have h62 := Rtl.Sm2.n1730.eq_1 i r
  have h63 := Rtl.Sm2.n1733.eq_1 i r
  have h64 := Rtl.Sm2.n736.eq_1 i r
  have h65 := Rtl.Sm2.n738.eq_1 i r
  have h66 := Rtl.Sm2.n734.eq_1 i r
  have h67 := Rtl.Sm2.n2550.eq_1 i r
  have h68 := Rtl.Sm2.n2555.eq_1 i r
  have h69 := Rtl.Sm2.n719.eq_1 i r
  have h70 := Rtl.Sm2.n720.eq_1 i r
  have h71 := Rtl.Sm2.n4562.eq_1 i r
  have h72 := Rtl.Sm2.n1025.eq_1 i r
  have h73 := Rtl.Sm2.n1028.eq_1 i r
  have h74 := Rtl.Sm2.n1380.eq_1 i r
  have h75 := Rtl.Sm2.n1382.eq_1 i r
  have h76 := Rtl.Sm2.n2535.eq_1 i r
  have h77 := Rtl.Sm2.n2540.eq_1 i r
  have h78 := Rtl.Sm2.n2895.eq_1 i r
  have h79 := Rtl.Sm2.n2897.eq_1 i r
  have h80 := Rtl.Sm2.n668.eq_1 i r
  have h81 := Rtl.Sm2.n3418.eq_1 i r
  have h82 := Rtl.Sm2.n3420.eq_1 i r
  have h83 := Rtl.Sm2.w_x_w.eq_1 i r
  have h84 := Rtl.Sm2.n4381.eq_1 i r
  have h85 := Rtl.Sm2.n4383.eq_1 i r
  have h86 := Rtl.Sm2.n4385.eq_1 i r
  bv_decide (config := { timeout := 600 })

/-- The register `y` after a clock, which depends on 87 nets. -/
theorem y (i : In) (r : Regs) : (Rtl.Sm2.next i r).y = (Spec.next 2#2 i r).y := by
  show (Rtl.Sm2.n4376 i r) = _
  dsimp only [Spec.next]
  simp only [rtl_spec]
  have h0 := Rtl.Sm2.w_instr_o.eq_1 i r
  have h1 := Rtl.Sm2.n529.eq_1 i r
  have h2 := Rtl.Sm2.w_n.eq_1 i r
  have h3 := Rtl.Sm2.n520.eq_1 i r
  have h4 := Rtl.Sm2.n521.eq_1 i r
  have h5 := Rtl.Sm2.w_tick.eq_1 i r
  have h6 := Rtl.Sm2.n523.eq_1 i r
  have h7 := Rtl.Sm2.n524.eq_1 i r
  have h8 := Rtl.Sm2.n525.eq_1 i r
  have h9 := Rtl.Sm2.n526.eq_1 i r
  have h10 := Rtl.Sm2.w_executing.eq_1 i r
  have h11 := Rtl.Sm2.n39330.eq_1 i r
  have h12 := Rtl.Sm2.n545.eq_1 i r
  have h13 := Rtl.Sm2.n546.eq_1 i r
  have h14 := Rtl.Sm2.n547.eq_1 i r
  have h15 := Rtl.Sm2.n548.eq_1 i r
  have h16 := Rtl.Sm2.n500.eq_1 i r
  have h17 := Rtl.Sm2.w_pull_thr.eq_1 i r
  have h18 := Rtl.Sm2.n549.eq_1 i r
  have h19 := Rtl.Sm2.n550.eq_1 i r
  have h20 := Rtl.Sm2.n551.eq_1 i r
  have h21 := Rtl.Sm2.w_autopull_refill.eq_1 i r
  have h22 := Rtl.Sm2.n4031.eq_1 i r
  have h23 := Rtl.Sm2.n4033.eq_1 i r
  have h24 := Rtl.Sm2.n4037.eq_1 i r
  have h25 := Rtl.Sm2.n4039.eq_1 i r
  have h26 := Rtl.Sm2.n859.eq_1 i r
  have h27 := Rtl.Sm2.n860.eq_1 i r
  have h28 := Rtl.Sm2.n861.eq_1 i r
  have h29 := Rtl.Sm2.w_in_pins.eq_1 i r
  have h30 := Rtl.Sm2.n25160.eq_1 i r
  have h31 := Rtl.Sm2.n30070.eq_1 i r
  have h32 := Rtl.Sm2.n702.eq_1 i r
  have h33 := Rtl.Sm2.n706.eq_1 i r
  have h34 := Rtl.Sm2.n735.eq_1 i r
  have h35 := Rtl.Sm2.n514.eq_1 i r
  have h36 := Rtl.Sm2.w_host_pop_ok.eq_1 i r
  have h37 := Rtl.Sm2.n24310.eq_1 i r
  have h38 := Rtl.Sm2.n38980.eq_1 i r
  have h39 := Rtl.Sm2.n38870.eq_1 i r
  have h40 := Rtl.Sm2.n39160.eq_1 i r
  have h41 := Rtl.Sm2.n38910.eq_1 i r
  have h42 := Rtl.Sm2.n38920.eq_1 i r
  have h43 := Rtl.Sm2.n4570.eq_1 i r
  have h44 := Rtl.Sm2.w_tx_level_eff.eq_1 i r
  have h45 := Rtl.Sm2.w_rx_level_eff.eq_1 i r
  have h46 := Rtl.Sm2.w_status_lvl.eq_1 i r
  have h47 := Rtl.Sm2.n555.eq_1 i r
  have h48 := Rtl.Sm2.w_status_val.eq_1 i r
  have h49 := Rtl.Sm2.n17420.eq_1 i r
  have h50 := Rtl.Sm2.n17430.eq_1 i r
  have h51 := Rtl.Sm2.n17440.eq_1 i r
  have h52 := Rtl.Sm2.n17450.eq_1 i r
  have h53 := Rtl.Sm2.n17460.eq_1 i r
  have h54 := Rtl.Sm2.n17470.eq_1 i r
  have h55 := Rtl.Sm2.n17480.eq_1 i r
  have h56 := Rtl.Sm2.n1741.eq_1 i r
  have h57 := Rtl.Sm2.n1749.eq_1 i r
  have h58 := Rtl.Sm2.n1751.eq_1 i r
  have h59 := Rtl.Sm2.n753.eq_1 i r
  have h60 := Rtl.Sm2.n17310.eq_1 i r
  have h61 := Rtl.Sm2.n17320.eq_1 i r
  have h62 := Rtl.Sm2.n1730.eq_1 i r
  have h63 := Rtl.Sm2.n1733.eq_1 i r
  have h64 := Rtl.Sm2.n736.eq_1 i r
  have h65 := Rtl.Sm2.n738.eq_1 i r
  have h66 := Rtl.Sm2.n734.eq_1 i r
  have h67 := Rtl.Sm2.n2550.eq_1 i r
  have h68 := Rtl.Sm2.n2555.eq_1 i r
  have h69 := Rtl.Sm2.n719.eq_1 i r
  have h70 := Rtl.Sm2.n720.eq_1 i r
  have h71 := Rtl.Sm2.n4562.eq_1 i r
  have h72 := Rtl.Sm2.n1008.eq_1 i r
  have h73 := Rtl.Sm2.n1011.eq_1 i r
  have h74 := Rtl.Sm2.n1365.eq_1 i r
  have h75 := Rtl.Sm2.n1367.eq_1 i r
  have h76 := Rtl.Sm2.n2515.eq_1 i r
  have h77 := Rtl.Sm2.n2520.eq_1 i r
  have h78 := Rtl.Sm2.n2883.eq_1 i r
  have h79 := Rtl.Sm2.n2885.eq_1 i r
  have h80 := Rtl.Sm2.n671.eq_1 i r
  have h81 := Rtl.Sm2.n3399.eq_1 i r
  have h82 := Rtl.Sm2.n3401.eq_1 i r
  have h83 := Rtl.Sm2.w_y_w.eq_1 i r
  have h84 := Rtl.Sm2.n4372.eq_1 i r
  have h85 := Rtl.Sm2.n4374.eq_1 i r
  have h86 := Rtl.Sm2.n4376.eq_1 i r
  bv_decide (config := { timeout := 600 })

end Rtl.Sm2Eq
