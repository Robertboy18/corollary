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

/-- The output `u_rx_wdata`, which depends on 72 nets. -/
theorem out_u_rx_wdata (i : In) (r : Regs) : Rtl.Sm0.out_u_rx_wdata i r = Spec.outRxData 0#2 i r := by
  show (Rtl.Sm0.w_rx_wdata i r) = _
  simp only [rtl_spec]
  have h0 := Rtl.Sm0.w_instr_o.eq_1 i r
  have h1 := Rtl.Sm0.n529.eq_1 i r
  have h2 := Rtl.Sm0.w_n.eq_1 i r
  have h3 := Rtl.Sm0.n710.eq_1 i r
  have h4 := Rtl.Sm0.n520.eq_1 i r
  have h5 := Rtl.Sm0.n521.eq_1 i r
  have h6 := Rtl.Sm0.w_tick.eq_1 i r
  have h7 := Rtl.Sm0.n523.eq_1 i r
  have h8 := Rtl.Sm0.n524.eq_1 i r
  have h9 := Rtl.Sm0.n525.eq_1 i r
  have h10 := Rtl.Sm0.n526.eq_1 i r
  have h11 := Rtl.Sm0.w_executing.eq_1 i r
  have h12 := Rtl.Sm0.n39330.eq_1 i r
  have h13 := Rtl.Sm0.n545.eq_1 i r
  have h14 := Rtl.Sm0.n546.eq_1 i r
  have h15 := Rtl.Sm0.n547.eq_1 i r
  have h16 := Rtl.Sm0.n548.eq_1 i r
  have h17 := Rtl.Sm0.n500.eq_1 i r
  have h18 := Rtl.Sm0.w_pull_thr.eq_1 i r
  have h19 := Rtl.Sm0.n549.eq_1 i r
  have h20 := Rtl.Sm0.n550.eq_1 i r
  have h21 := Rtl.Sm0.n551.eq_1 i r
  have h22 := Rtl.Sm0.w_autopull_refill.eq_1 i r
  have h23 := Rtl.Sm0.n4037.eq_1 i r
  have h24 := Rtl.Sm0.n4039.eq_1 i r
  have h25 := Rtl.Sm0.n859.eq_1 i r
  have h26 := Rtl.Sm0.n860.eq_1 i r
  have h27 := Rtl.Sm0.n861.eq_1 i r
  have h28 := Rtl.Sm0.w_in_pins.eq_1 i r
  have h29 := Rtl.Sm0.n31220.eq_1 i r
  have h30 := Rtl.Sm0.n24970.eq_1 i r
  have h31 := Rtl.Sm0.n25160.eq_1 i r
  have h32 := Rtl.Sm0.n25360.eq_1 i r
  have h33 := Rtl.Sm0.n24350.eq_1 i r
  have h34 := Rtl.Sm0.n3121.eq_1 i r
  have h35 := Rtl.Sm0.n30070.eq_1 i r
  have h36 := Rtl.Sm0.n3127.eq_1 i r
  have h37 := Rtl.Sm0.n3129.eq_1 i r
  have h38 := Rtl.Sm0.n702.eq_1 i r
  have h39 := Rtl.Sm0.n706.eq_1 i r
  have h40 := Rtl.Sm0.n708.eq_1 i r
  have h41 := Rtl.Sm0.n514.eq_1 i r
  have h42 := Rtl.Sm0.w_host_pop_ok.eq_1 i r
  have h43 := Rtl.Sm0.n517.eq_1 i r
  have h44 := Rtl.Sm0.w_rx_full_eff.eq_1 i r
  have h45 := Rtl.Sm0.n498.eq_1 i r
  have h46 := Rtl.Sm0.w_push_thr.eq_1 i r
  have h47 := Rtl.Sm0.n745.eq_1 i r
  have h48 := Rtl.Sm0.n746.eq_1 i r
  have h49 := Rtl.Sm0.n711.eq_1 i r
  have h50 := Rtl.Sm0.n712.eq_1 i r
  have h51 := Rtl.Sm0.n713.eq_1 i r
  have h52 := Rtl.Sm0.n714.eq_1 i r
  have h53 := Rtl.Sm0.n701.eq_1 i r
  have h54 := Rtl.Sm0.n703.eq_1 i r
  have h55 := Rtl.Sm0.n704.eq_1 i r
  have h56 := Rtl.Sm0.n707.eq_1 i r
  have h57 := Rtl.Sm0.n709.eq_1 i r
  have h58 := Rtl.Sm0.n2141.eq_1 i r
  have h59 := Rtl.Sm0.n2148.eq_1 i r
  have h60 := Rtl.Sm0.n2189.eq_1 i r
  have h61 := Rtl.Sm0.n2193.eq_1 i r
  have h62 := Rtl.Sm0.n2269.eq_1 i r
  have h63 := Rtl.Sm0.n2271.eq_1 i r
  have h64 := Rtl.Sm0.n3082.eq_1 i r
  have h65 := Rtl.Sm0.n3084.eq_1 i r
  have h66 := Rtl.Sm0.n2941.eq_1 i r
  have h67 := Rtl.Sm0.n2945.eq_1 i r
  have h68 := Rtl.Sm0.n3017.eq_1 i r
  have h69 := Rtl.Sm0.n3019.eq_1 i r
  have h70 := Rtl.Sm0.n3923.eq_1 i r
  have h71 := Rtl.Sm0.w_rx_wdata.eq_1 i r
  bv_decide (config := { timeout := 600 })

end Rtl.Sm0Eq
