import Rtl.SpecSimp
import Rtl.Sm1
set_option linter.all false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-!
# State machine 1: the netlist does what the specification says

`Rtl.Sm1` is the netlist of state machine 1, as Yosys makes it from the Verilog. `Rtl.Spec` says in
readable definitions what a state machine does in one clock. Each theorem here is about one register
or one output, and says that the two agree whatever the inputs and the registers hold. Its proof has
the nets on which the register or output depends as hypotheses. The rest is up to `bv_decide`, which
asks a SAT solver and checks the answer in Lean.

Written by `tools/rtl/mkeq.py`.
-/

namespace Rtl.Sm1Eq
open Rtl.Sm

/-- The register `crc` after a clock, which depends on 116 nets. -/
theorem crc (i : In) (r : Regs) : (Rtl.Sm1.next i r).crc = (Spec.next 1#2 i r).crc := by
  show (Rtl.Sm1.n4349 i r) = _
  dsimp only [Spec.next]
  simp only [rtl_spec]
  have h0 := Rtl.Sm1.w_instr_o.eq_1 i r
  have h1 := Rtl.Sm1.n529.eq_1 i r
  have h2 := Rtl.Sm1.w_n.eq_1 i r
  have h3 := Rtl.Sm1.n710.eq_1 i r
  have h4 := Rtl.Sm1.n520.eq_1 i r
  have h5 := Rtl.Sm1.n521.eq_1 i r
  have h6 := Rtl.Sm1.w_tick.eq_1 i r
  have h7 := Rtl.Sm1.n523.eq_1 i r
  have h8 := Rtl.Sm1.n524.eq_1 i r
  have h9 := Rtl.Sm1.n525.eq_1 i r
  have h10 := Rtl.Sm1.n526.eq_1 i r
  have h11 := Rtl.Sm1.w_executing.eq_1 i r
  have h12 := Rtl.Sm1.n39330.eq_1 i r
  have h13 := Rtl.Sm1.n545.eq_1 i r
  have h14 := Rtl.Sm1.n546.eq_1 i r
  have h15 := Rtl.Sm1.n547.eq_1 i r
  have h16 := Rtl.Sm1.n548.eq_1 i r
  have h17 := Rtl.Sm1.n500.eq_1 i r
  have h18 := Rtl.Sm1.w_pull_thr.eq_1 i r
  have h19 := Rtl.Sm1.n549.eq_1 i r
  have h20 := Rtl.Sm1.n550.eq_1 i r
  have h21 := Rtl.Sm1.n551.eq_1 i r
  have h22 := Rtl.Sm1.w_autopull_refill.eq_1 i r
  have h23 := Rtl.Sm1.n4031.eq_1 i r
  have h24 := Rtl.Sm1.n4033.eq_1 i r
  have h25 := Rtl.Sm1.n4037.eq_1 i r
  have h26 := Rtl.Sm1.n4039.eq_1 i r
  have h27 := Rtl.Sm1.n859.eq_1 i r
  have h28 := Rtl.Sm1.n860.eq_1 i r
  have h29 := Rtl.Sm1.n861.eq_1 i r
  have h30 := Rtl.Sm1.w_in_pins.eq_1 i r
  have h31 := Rtl.Sm1.n31220.eq_1 i r
  have h32 := Rtl.Sm1.n24970.eq_1 i r
  have h33 := Rtl.Sm1.n25160.eq_1 i r
  have h34 := Rtl.Sm1.n25360.eq_1 i r
  have h35 := Rtl.Sm1.n24350.eq_1 i r
  have h36 := Rtl.Sm1.n3121.eq_1 i r
  have h37 := Rtl.Sm1.n30070.eq_1 i r
  have h38 := Rtl.Sm1.n3127.eq_1 i r
  have h39 := Rtl.Sm1.n3129.eq_1 i r
  have h40 := Rtl.Sm1.n702.eq_1 i r
  have h41 := Rtl.Sm1.n706.eq_1 i r
  have h42 := Rtl.Sm1.n735.eq_1 i r
  have h43 := Rtl.Sm1.n514.eq_1 i r
  have h44 := Rtl.Sm1.w_host_pop_ok.eq_1 i r
  have h45 := Rtl.Sm1.n517.eq_1 i r
  have h46 := Rtl.Sm1.w_rx_full_eff.eq_1 i r
  have h47 := Rtl.Sm1.n38870.eq_1 i r
  have h48 := Rtl.Sm1.n39160.eq_1 i r
  have h49 := Rtl.Sm1.w_tx_level_eff.eq_1 i r
  have h50 := Rtl.Sm1.w_rx_level_eff.eq_1 i r
  have h51 := Rtl.Sm1.w_status_lvl.eq_1 i r
  have h52 := Rtl.Sm1.n555.eq_1 i r
  have h53 := Rtl.Sm1.w_status_val.eq_1 i r
  have h54 := Rtl.Sm1.n17420.eq_1 i r
  have h55 := Rtl.Sm1.n17430.eq_1 i r
  have h56 := Rtl.Sm1.n17440.eq_1 i r
  have h57 := Rtl.Sm1.n17450.eq_1 i r
  have h58 := Rtl.Sm1.n17460.eq_1 i r
  have h59 := Rtl.Sm1.n17470.eq_1 i r
  have h60 := Rtl.Sm1.n17480.eq_1 i r
  have h61 := Rtl.Sm1.n1741.eq_1 i r
  have h62 := Rtl.Sm1.n1749.eq_1 i r
  have h63 := Rtl.Sm1.n1751.eq_1 i r
  have h64 := Rtl.Sm1.n753.eq_1 i r
  have h65 := Rtl.Sm1.n17310.eq_1 i r
  have h66 := Rtl.Sm1.n17320.eq_1 i r
  have h67 := Rtl.Sm1.n1730.eq_1 i r
  have h68 := Rtl.Sm1.n1733.eq_1 i r
  have h69 := Rtl.Sm1.n736.eq_1 i r
  have h70 := Rtl.Sm1.n738.eq_1 i r
  have h71 := Rtl.Sm1.n734.eq_1 i r
  have h72 := Rtl.Sm1.n2550.eq_1 i r
  have h73 := Rtl.Sm1.n2555.eq_1 i r
  have h74 := Rtl.Sm1.n719.eq_1 i r
  have h75 := Rtl.Sm1.n720.eq_1 i r
  have h76 := Rtl.Sm1.n498.eq_1 i r
  have h77 := Rtl.Sm1.w_push_thr.eq_1 i r
  have h78 := Rtl.Sm1.n2925.eq_1 i r
  have h79 := Rtl.Sm1.n2929.eq_1 i r
  have h80 := Rtl.Sm1.n711.eq_1 i r
  have h81 := Rtl.Sm1.n712.eq_1 i r
  have h82 := Rtl.Sm1.n713.eq_1 i r
  have h83 := Rtl.Sm1.n714.eq_1 i r
  have h84 := Rtl.Sm1.n3004.eq_1 i r
  have h85 := Rtl.Sm1.n3045.eq_1 i r
  have h86 := Rtl.Sm1.n24320.eq_1 i r
  have h87 := Rtl.Sm1.n717.eq_1 i r
  have h88 := Rtl.Sm1.n3047.eq_1 i r
  have h89 := Rtl.Sm1.n715.eq_1 i r
  have h90 := Rtl.Sm1.n716.eq_1 i r
  have h91 := Rtl.Sm1.n718.eq_1 i r
  have h92 := Rtl.Sm1.n743.eq_1 i r
  have h93 := Rtl.Sm1.n1325.eq_1 i r
  have h94 := Rtl.Sm1.n1327.eq_1 i r
  have h95 := Rtl.Sm1.n2715.eq_1 i r
  have h96 := Rtl.Sm1.n2717.eq_1 i r
  have h97 := Rtl.Sm1.n2727.eq_1 i r
  have h98 := Rtl.Sm1.n2729.eq_1 i r
  have h99 := Rtl.Sm1.n3763.eq_1 i r
  have h100 := Rtl.Sm1.n3766.eq_1 i r
  have h101 := Rtl.Sm1.n3773.eq_1 i r
  have h102 := Rtl.Sm1.n3776.eq_1 i r
  have h103 := Rtl.Sm1.n4000.eq_1 i r
  have h104 := Rtl.Sm1.n795.eq_1 i r
  have h105 := Rtl.Sm1.n796.eq_1 i r
  have h106 := Rtl.Sm1.n797.eq_1 i r
  have h107 := Rtl.Sm1.n791.eq_1 i r
  have h108 := Rtl.Sm1.n792.eq_1 i r
  have h109 := Rtl.Sm1.n793.eq_1 i r
  have h110 := Rtl.Sm1.n914.eq_1 i r
  have h111 := Rtl.Sm1.w_crc_w.eq_1 i r
  have h112 := Rtl.Sm1.n4343.eq_1 i r
  have h113 := Rtl.Sm1.n4345.eq_1 i r
  have h114 := Rtl.Sm1.n4347.eq_1 i r
  have h115 := Rtl.Sm1.n4349.eq_1 i r
  bv_decide (config := { timeout := 600 })

end Rtl.Sm1Eq
