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

/-- The register `isr_cnt` after a clock, which depends on 65 nets. -/
theorem isr_cnt (i : In) (r : Regs) : (Rtl.Sm0.next i r).isr_cnt = (Spec.next 0#2 i r).isr_cnt := by
  show (Rtl.Sm0.n4338 i r) = _
  dsimp only [Spec.next]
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
  have h23 := Rtl.Sm0.n4031.eq_1 i r
  have h24 := Rtl.Sm0.n4033.eq_1 i r
  have h25 := Rtl.Sm0.n24970.eq_1 i r
  have h26 := Rtl.Sm0.n30070.eq_1 i r
  have h27 := Rtl.Sm0.n514.eq_1 i r
  have h28 := Rtl.Sm0.w_host_pop_ok.eq_1 i r
  have h29 := Rtl.Sm0.n517.eq_1 i r
  have h30 := Rtl.Sm0.w_rx_full_eff.eq_1 i r
  have h31 := Rtl.Sm0.n38870.eq_1 i r
  have h32 := Rtl.Sm0.n39160.eq_1 i r
  have h33 := Rtl.Sm0.n719.eq_1 i r
  have h34 := Rtl.Sm0.n720.eq_1 i r
  have h35 := Rtl.Sm0.n498.eq_1 i r
  have h36 := Rtl.Sm0.w_push_thr.eq_1 i r
  have h37 := Rtl.Sm0.n745.eq_1 i r
  have h38 := Rtl.Sm0.n746.eq_1 i r
  have h39 := Rtl.Sm0.n711.eq_1 i r
  have h40 := Rtl.Sm0.n712.eq_1 i r
  have h41 := Rtl.Sm0.n713.eq_1 i r
  have h42 := Rtl.Sm0.n714.eq_1 i r
  have h43 := Rtl.Sm0.n1312.eq_1 i r
  have h44 := Rtl.Sm0.n1314.eq_1 i r
  have h45 := Rtl.Sm0.n2034.eq_1 i r
  have h46 := Rtl.Sm0.n2043.eq_1 i r
  have h47 := Rtl.Sm0.n2107.eq_1 i r
  have h48 := Rtl.Sm0.n2114.eq_1 i r
  have h49 := Rtl.Sm0.n2231.eq_1 i r
  have h50 := Rtl.Sm0.n2235.eq_1 i r
  have h51 := Rtl.Sm0.n2302.eq_1 i r
  have h52 := Rtl.Sm0.n2304.eq_1 i r
  have h53 := Rtl.Sm0.n2481.eq_1 i r
  have h54 := Rtl.Sm0.n2486.eq_1 i r
  have h55 := Rtl.Sm0.n2847.eq_1 i r
  have h56 := Rtl.Sm0.n2849.eq_1 i r
  have h57 := Rtl.Sm0.n2973.eq_1 i r
  have h58 := Rtl.Sm0.n2977.eq_1 i r
  have h59 := Rtl.Sm0.n3056.eq_1 i r
  have h60 := Rtl.Sm0.n3058.eq_1 i r
  have h61 := Rtl.Sm0.w_isr_cnt_w.eq_1 i r
  have h62 := Rtl.Sm0.n4334.eq_1 i r
  have h63 := Rtl.Sm0.n4336.eq_1 i r
  have h64 := Rtl.Sm0.n4338.eq_1 i r
  bv_decide (config := { timeout := 600 })

/-- The register `osr_cnt` after a clock, which depends on 58 nets. -/
theorem osr_cnt (i : In) (r : Regs) : (Rtl.Sm0.next i r).osr_cnt = (Spec.next 0#2 i r).osr_cnt := by
  show (Rtl.Sm0.n4329 i r) = _
  dsimp only [Spec.next]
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
  have h24 := Rtl.Sm0.n739.eq_1 i r
  have h25 := Rtl.Sm0.n24970.eq_1 i r
  have h26 := Rtl.Sm0.n25160.eq_1 i r
  have h27 := Rtl.Sm0.n25360.eq_1 i r
  have h28 := Rtl.Sm0.n24350.eq_1 i r
  have h29 := Rtl.Sm0.n747.eq_1 i r
  have h30 := Rtl.Sm0.n748.eq_1 i r
  have h31 := Rtl.Sm0.n749.eq_1 i r
  have h32 := Rtl.Sm0.n24310.eq_1 i r
  have h33 := Rtl.Sm0.n38870.eq_1 i r
  have h34 := Rtl.Sm0.n39160.eq_1 i r
  have h35 := Rtl.Sm0.n719.eq_1 i r
  have h36 := Rtl.Sm0.n720.eq_1 i r
  have h37 := Rtl.Sm0.n24670.eq_1 i r
  have h38 := Rtl.Sm0.n24320.eq_1 i r
  have h39 := Rtl.Sm0.n4564.eq_1 i r
  have h40 := Rtl.Sm0.n740.eq_1 i r
  have h41 := Rtl.Sm0.n1296.eq_1 i r
  have h42 := Rtl.Sm0.n1304.eq_1 i r
  have h43 := Rtl.Sm0.n1799.eq_1 i r
  have h44 := Rtl.Sm0.n1809.eq_1 i r
  have h45 := Rtl.Sm0.n1872.eq_1 i r
  have h46 := Rtl.Sm0.n1880.eq_1 i r
  have h47 := Rtl.Sm0.n1965.eq_1 i r
  have h48 := Rtl.Sm0.n1970.eq_1 i r
  have h49 := Rtl.Sm0.n2346.eq_1 i r
  have h50 := Rtl.Sm0.n2348.eq_1 i r
  have h51 := Rtl.Sm0.n741.eq_1 i r
  have h52 := Rtl.Sm0.n2835.eq_1 i r
  have h53 := Rtl.Sm0.n2837.eq_1 i r
  have h54 := Rtl.Sm0.w_osr_cnt_w.eq_1 i r
  have h55 := Rtl.Sm0.n4325.eq_1 i r
  have h56 := Rtl.Sm0.n4327.eq_1 i r
  have h57 := Rtl.Sm0.n4329.eq_1 i r
  bv_decide (config := { timeout := 600 })

/-- The register `f_txstall` after a clock, which depends on 44 nets. -/
theorem f_txstall (i : In) (r : Regs) : (Rtl.Sm0.next i r).f_txstall = (Spec.next 0#2 i r).f_txstall := by
  show (Rtl.Sm0.n840 i r) = _
  dsimp only [Spec.next]
  simp only [rtl_spec]
  have h0 := Rtl.Sm0.w_instr_o.eq_1 i r
  have h1 := Rtl.Sm0.n520.eq_1 i r
  have h2 := Rtl.Sm0.n521.eq_1 i r
  have h3 := Rtl.Sm0.w_tick.eq_1 i r
  have h4 := Rtl.Sm0.n523.eq_1 i r
  have h5 := Rtl.Sm0.n524.eq_1 i r
  have h6 := Rtl.Sm0.n525.eq_1 i r
  have h7 := Rtl.Sm0.n526.eq_1 i r
  have h8 := Rtl.Sm0.w_executing.eq_1 i r
  have h9 := Rtl.Sm0.n39330.eq_1 i r
  have h10 := Rtl.Sm0.n545.eq_1 i r
  have h11 := Rtl.Sm0.n546.eq_1 i r
  have h12 := Rtl.Sm0.n547.eq_1 i r
  have h13 := Rtl.Sm0.n548.eq_1 i r
  have h14 := Rtl.Sm0.n500.eq_1 i r
  have h15 := Rtl.Sm0.w_pull_thr.eq_1 i r
  have h16 := Rtl.Sm0.n549.eq_1 i r
  have h17 := Rtl.Sm0.n550.eq_1 i r
  have h18 := Rtl.Sm0.n551.eq_1 i r
  have h19 := Rtl.Sm0.w_autopull_refill.eq_1 i r
  have h20 := Rtl.Sm0.n4031.eq_1 i r
  have h21 := Rtl.Sm0.n4033.eq_1 i r
  have h22 := Rtl.Sm0.n747.eq_1 i r
  have h23 := Rtl.Sm0.n748.eq_1 i r
  have h24 := Rtl.Sm0.n749.eq_1 i r
  have h25 := Rtl.Sm0.n39160.eq_1 i r
  have h26 := Rtl.Sm0.n719.eq_1 i r
  have h27 := Rtl.Sm0.n720.eq_1 i r
  have h28 := Rtl.Sm0.n2014.eq_1 i r
  have h29 := Rtl.Sm0.n2023.eq_1 i r
  have h30 := Rtl.Sm0.n1855.eq_1 i r
  have h31 := Rtl.Sm0.n1863.eq_1 i r
  have h32 := Rtl.Sm0.n1951.eq_1 i r
  have h33 := Rtl.Sm0.n1956.eq_1 i r
  have h34 := Rtl.Sm0.n2324.eq_1 i r
  have h35 := Rtl.Sm0.n2326.eq_1 i r
  have h36 := Rtl.Sm0.n2607.eq_1 i r
  have h37 := Rtl.Sm0.n2609.eq_1 i r
  have h38 := Rtl.Sm0.n3914.eq_1 i r
  have h39 := Rtl.Sm0.w_set_txstall.eq_1 i r
  have h40 := Rtl.Sm0.n837.eq_1 i r
  have h41 := Rtl.Sm0.n838.eq_1 i r
  have h42 := Rtl.Sm0.n839.eq_1 i r
  have h43 := Rtl.Sm0.n840.eq_1 i r
  bv_decide (config := { timeout := 600 })

/-- The register `f_txover` after a clock, which depends on 40 nets. -/
theorem f_txover (i : In) (r : Regs) : (Rtl.Sm0.next i r).f_txover = (Spec.next 0#2 i r).f_txover := by
  show (Rtl.Sm0.n845 i r) = _
  dsimp only [Spec.next]
  simp only [rtl_spec]
  have h0 := Rtl.Sm0.w_instr_o.eq_1 i r
  have h1 := Rtl.Sm0.n520.eq_1 i r
  have h2 := Rtl.Sm0.n521.eq_1 i r
  have h3 := Rtl.Sm0.w_tick.eq_1 i r
  have h4 := Rtl.Sm0.n523.eq_1 i r
  have h5 := Rtl.Sm0.n524.eq_1 i r
  have h6 := Rtl.Sm0.n525.eq_1 i r
  have h7 := Rtl.Sm0.n526.eq_1 i r
  have h8 := Rtl.Sm0.w_executing.eq_1 i r
  have h9 := Rtl.Sm0.n39330.eq_1 i r
  have h10 := Rtl.Sm0.n545.eq_1 i r
  have h11 := Rtl.Sm0.n546.eq_1 i r
  have h12 := Rtl.Sm0.n547.eq_1 i r
  have h13 := Rtl.Sm0.n548.eq_1 i r
  have h14 := Rtl.Sm0.n500.eq_1 i r
  have h15 := Rtl.Sm0.w_pull_thr.eq_1 i r
  have h16 := Rtl.Sm0.n549.eq_1 i r
  have h17 := Rtl.Sm0.n550.eq_1 i r
  have h18 := Rtl.Sm0.n551.eq_1 i r
  have h19 := Rtl.Sm0.w_autopull_refill.eq_1 i r
  have h20 := Rtl.Sm0.n511.eq_1 i r
  have h21 := Rtl.Sm0.n4025.eq_1 i r
  have h22 := Rtl.Sm0.n1906.eq_1 i r
  have h23 := Rtl.Sm0.n1914.eq_1 i r
  have h24 := Rtl.Sm0.n747.eq_1 i r
  have h25 := Rtl.Sm0.n748.eq_1 i r
  have h26 := Rtl.Sm0.n749.eq_1 i r
  have h27 := Rtl.Sm0.n1937.eq_1 i r
  have h28 := Rtl.Sm0.n1942.eq_1 i r
  have h29 := Rtl.Sm0.n2335.eq_1 i r
  have h30 := Rtl.Sm0.n2337.eq_1 i r
  have h31 := Rtl.Sm0.n3941.eq_1 i r
  have h32 := Rtl.Sm0.w_tx_pop.eq_1 i r
  have h33 := Rtl.Sm0.n512.eq_1 i r
  have h34 := Rtl.Sm0.w_host_push_ok.eq_1 i r
  have h35 := Rtl.Sm0.n841.eq_1 i r
  have h36 := Rtl.Sm0.n842.eq_1 i r
  have h37 := Rtl.Sm0.n843.eq_1 i r
  have h38 := Rtl.Sm0.n844.eq_1 i r
  have h39 := Rtl.Sm0.n845.eq_1 i r
  bv_decide (config := { timeout := 600 })

/-- The register `f_rxunder` after a clock, which depends on 4 nets. -/
theorem f_rxunder (i : In) (r : Regs) : (Rtl.Sm0.next i r).f_rxunder = (Spec.next 0#2 i r).f_rxunder := by
  show (Rtl.Sm0.n849 i r) = _
  dsimp only [Spec.next]
  simp only [rtl_spec]
  have h0 := Rtl.Sm0.n846.eq_1 i r
  have h1 := Rtl.Sm0.n847.eq_1 i r
  have h2 := Rtl.Sm0.n848.eq_1 i r
  have h3 := Rtl.Sm0.n849.eq_1 i r
  bv_decide (config := { timeout := 600 })

/-- The register `f_rxstall` after a clock, which depends on 43 nets. -/
theorem f_rxstall (i : In) (r : Regs) : (Rtl.Sm0.next i r).f_rxstall = (Spec.next 0#2 i r).f_rxstall := by
  show (Rtl.Sm0.n853 i r) = _
  dsimp only [Spec.next]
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
  have h13 := Rtl.Sm0.n30070.eq_1 i r
  have h14 := Rtl.Sm0.n514.eq_1 i r
  have h15 := Rtl.Sm0.w_host_pop_ok.eq_1 i r
  have h16 := Rtl.Sm0.n517.eq_1 i r
  have h17 := Rtl.Sm0.w_rx_full_eff.eq_1 i r
  have h18 := Rtl.Sm0.n2003.eq_1 i r
  have h19 := Rtl.Sm0.n2073.eq_1 i r
  have h20 := Rtl.Sm0.n2080.eq_1 i r
  have h21 := Rtl.Sm0.n498.eq_1 i r
  have h22 := Rtl.Sm0.w_push_thr.eq_1 i r
  have h23 := Rtl.Sm0.n745.eq_1 i r
  have h24 := Rtl.Sm0.n746.eq_1 i r
  have h25 := Rtl.Sm0.n2175.eq_1 i r
  have h26 := Rtl.Sm0.n2179.eq_1 i r
  have h27 := Rtl.Sm0.n2258.eq_1 i r
  have h28 := Rtl.Sm0.n2260.eq_1 i r
  have h29 := Rtl.Sm0.n2925.eq_1 i r
  have h30 := Rtl.Sm0.n2929.eq_1 i r
  have h31 := Rtl.Sm0.n711.eq_1 i r
  have h32 := Rtl.Sm0.n712.eq_1 i r
  have h33 := Rtl.Sm0.n713.eq_1 i r
  have h34 := Rtl.Sm0.n714.eq_1 i r
  have h35 := Rtl.Sm0.n3004.eq_1 i r
  have h36 := Rtl.Sm0.n3045.eq_1 i r
  have h37 := Rtl.Sm0.n3905.eq_1 i r
  have h38 := Rtl.Sm0.w_set_rxstall.eq_1 i r
  have h39 := Rtl.Sm0.n850.eq_1 i r
  have h40 := Rtl.Sm0.n851.eq_1 i r
  have h41 := Rtl.Sm0.n852.eq_1 i r
  have h42 := Rtl.Sm0.n853.eq_1 i r
  bv_decide (config := { timeout := 600 })

/-- The register `stalled` after a clock, which depends on 95 nets. -/
theorem stalled (i : In) (r : Regs) : (Rtl.Sm0.next i r).stalled = (Spec.next 0#2 i r).stalled := by
  show (Rtl.Sm0.n4266 i r) = _
  dsimp only [Spec.next]
  simp only [rtl_spec]
  have h0 := Rtl.Sm0.w_instr_o.eq_1 i r
  have h1 := Rtl.Sm0.n682.eq_1 i r
  have h2 := Rtl.Sm0.n529.eq_1 i r
  have h3 := Rtl.Sm0.w_n.eq_1 i r
  have h4 := Rtl.Sm0.n710.eq_1 i r
  have h5 := Rtl.Sm0.n520.eq_1 i r
  have h6 := Rtl.Sm0.n521.eq_1 i r
  have h7 := Rtl.Sm0.w_tick.eq_1 i r
  have h8 := Rtl.Sm0.n523.eq_1 i r
  have h9 := Rtl.Sm0.n524.eq_1 i r
  have h10 := Rtl.Sm0.n525.eq_1 i r
  have h11 := Rtl.Sm0.n526.eq_1 i r
  have h12 := Rtl.Sm0.w_executing.eq_1 i r
  have h13 := Rtl.Sm0.n39330.eq_1 i r
  have h14 := Rtl.Sm0.n545.eq_1 i r
  have h15 := Rtl.Sm0.n546.eq_1 i r
  have h16 := Rtl.Sm0.n547.eq_1 i r
  have h17 := Rtl.Sm0.n548.eq_1 i r
  have h18 := Rtl.Sm0.n500.eq_1 i r
  have h19 := Rtl.Sm0.w_pull_thr.eq_1 i r
  have h20 := Rtl.Sm0.n549.eq_1 i r
  have h21 := Rtl.Sm0.n550.eq_1 i r
  have h22 := Rtl.Sm0.n551.eq_1 i r
  have h23 := Rtl.Sm0.w_autopull_refill.eq_1 i r
  have h24 := Rtl.Sm0.n4031.eq_1 i r
  have h25 := Rtl.Sm0.n4033.eq_1 i r
  have h26 := Rtl.Sm0.n686.eq_1 i r
  have h27 := Rtl.Sm0.n30070.eq_1 i r
  have h28 := Rtl.Sm0.n747.eq_1 i r
  have h29 := Rtl.Sm0.n748.eq_1 i r
  have h30 := Rtl.Sm0.n749.eq_1 i r
  have h31 := Rtl.Sm0.n514.eq_1 i r
  have h32 := Rtl.Sm0.w_host_pop_ok.eq_1 i r
  have h33 := Rtl.Sm0.n517.eq_1 i r
  have h34 := Rtl.Sm0.w_rx_full_eff.eq_1 i r
  have h35 := Rtl.Sm0.n38980.eq_1 i r
  have h36 := Rtl.Sm0.n39160.eq_1 i r
  have h37 := Rtl.Sm0.n38910.eq_1 i r
  have h38 := Rtl.Sm0.n719.eq_1 i r
  have h39 := Rtl.Sm0.n720.eq_1 i r
  have h40 := Rtl.Sm0.n2014.eq_1 i r
  have h41 := Rtl.Sm0.n2023.eq_1 i r
  have h42 := Rtl.Sm0.n1855.eq_1 i r
  have h43 := Rtl.Sm0.n1863.eq_1 i r
  have h44 := Rtl.Sm0.n1951.eq_1 i r
  have h45 := Rtl.Sm0.n1956.eq_1 i r
  have h46 := Rtl.Sm0.n2607.eq_1 i r
  have h47 := Rtl.Sm0.n2609.eq_1 i r
  have h48 := Rtl.Sm0.n498.eq_1 i r
  have h49 := Rtl.Sm0.w_push_thr.eq_1 i r
  have h50 := Rtl.Sm0.n745.eq_1 i r
  have h51 := Rtl.Sm0.n746.eq_1 i r
  have h52 := Rtl.Sm0.n2925.eq_1 i r
  have h53 := Rtl.Sm0.n2929.eq_1 i r
  have h54 := Rtl.Sm0.n711.eq_1 i r
  have h55 := Rtl.Sm0.n712.eq_1 i r
  have h56 := Rtl.Sm0.n713.eq_1 i r
  have h57 := Rtl.Sm0.n714.eq_1 i r
  have h58 := Rtl.Sm0.n3004.eq_1 i r
  have h59 := Rtl.Sm0.n3045.eq_1 i r
  have h60 := Rtl.Sm0.n3047.eq_1 i r
  have h61 := Rtl.Sm0.n680.eq_1 i r
  have h62 := Rtl.Sm0.n681.eq_1 i r
  have h63 := Rtl.Sm0.n683.eq_1 i r
  have h64 := Rtl.Sm0.n684.eq_1 i r
  have h65 := Rtl.Sm0.n687.eq_1 i r
  have h66 := Rtl.Sm0.n688.eq_1 i r
  have h67 := Rtl.Sm0.n1043.eq_1 i r
  have h68 := Rtl.Sm0.n1052.eq_1 i r
  have h69 := Rtl.Sm0.n1060.eq_1 i r
  have h70 := Rtl.Sm0.n1067.eq_1 i r
  have h71 := Rtl.Sm0.n1143.eq_1 i r
  have h72 := Rtl.Sm0.n1148.eq_1 i r
  have h73 := Rtl.Sm0.n1224.eq_1 i r
  have h74 := Rtl.Sm0.n1226.eq_1 i r
  have h75 := Rtl.Sm0.n2090.eq_1 i r
  have h76 := Rtl.Sm0.n2097.eq_1 i r
  have h77 := Rtl.Sm0.n2217.eq_1 i r
  have h78 := Rtl.Sm0.n2221.eq_1 i r
  have h79 := Rtl.Sm0.n2291.eq_1 i r
  have h80 := Rtl.Sm0.n2293.eq_1 i r
  have h81 := Rtl.Sm0.n33620.eq_1 i r
  have h82 := Rtl.Sm0.n3180.eq_1 i r
  have h83 := Rtl.Sm0.n3182.eq_1 i r
  have h84 := Rtl.Sm0.n3184.eq_1 i r
  have h85 := Rtl.Sm0.n33340.eq_1 i r
  have h86 := Rtl.Sm0.n32490.eq_1 i r
  have h87 := Rtl.Sm0.n3230.eq_1 i r
  have h88 := Rtl.Sm0.n3234.eq_1 i r
  have h89 := Rtl.Sm0.n3963.eq_1 i r
  have h90 := Rtl.Sm0.w_stall.eq_1 i r
  have h91 := Rtl.Sm0.n4259.eq_1 i r
  have h92 := Rtl.Sm0.n4262.eq_1 i r
  have h93 := Rtl.Sm0.n4264.eq_1 i r
  have h94 := Rtl.Sm0.n4266.eq_1 i r
  bv_decide (config := { timeout := 600 })

/-- The register `div_count` after a clock, which depends on 8 nets. -/
theorem div_count (i : In) (r : Regs) : (Rtl.Sm0.next i r).div_count = (Spec.next 0#2 i r).div_count := by
  show (Rtl.Sm0.n4256 i r) = _
  dsimp only [Spec.next]
  simp only [rtl_spec]
  have h0 := Rtl.Sm0.n520.eq_1 i r
  have h1 := Rtl.Sm0.n508.eq_1 i r
  have h2 := Rtl.Sm0.n831.eq_1 i r
  have h3 := Rtl.Sm0.n509.eq_1 i r
  have h4 := Rtl.Sm0.w_div_minus1.eq_1 i r
  have h5 := Rtl.Sm0.n832.eq_1 i r
  have h6 := Rtl.Sm0.n4254.eq_1 i r
  have h7 := Rtl.Sm0.n4256.eq_1 i r
  bv_decide (config := { timeout := 600 })

/-- The output `u_tx_pop`, which depends on 32 nets. -/
theorem out_u_tx_pop (i : In) (r : Regs) : Rtl.Sm0.out_u_tx_pop i r = Spec.outTxPop 0#2 i r := by
  show (Rtl.Sm0.w_tx_pop i r) = _
  simp only [rtl_spec]
  have h0 := Rtl.Sm0.w_instr_o.eq_1 i r
  have h1 := Rtl.Sm0.n520.eq_1 i r
  have h2 := Rtl.Sm0.n521.eq_1 i r
  have h3 := Rtl.Sm0.w_tick.eq_1 i r
  have h4 := Rtl.Sm0.n523.eq_1 i r
  have h5 := Rtl.Sm0.n524.eq_1 i r
  have h6 := Rtl.Sm0.n525.eq_1 i r
  have h7 := Rtl.Sm0.n526.eq_1 i r
  have h8 := Rtl.Sm0.w_executing.eq_1 i r
  have h9 := Rtl.Sm0.n39330.eq_1 i r
  have h10 := Rtl.Sm0.n545.eq_1 i r
  have h11 := Rtl.Sm0.n546.eq_1 i r
  have h12 := Rtl.Sm0.n547.eq_1 i r
  have h13 := Rtl.Sm0.n548.eq_1 i r
  have h14 := Rtl.Sm0.n500.eq_1 i r
  have h15 := Rtl.Sm0.w_pull_thr.eq_1 i r
  have h16 := Rtl.Sm0.n549.eq_1 i r
  have h17 := Rtl.Sm0.n550.eq_1 i r
  have h18 := Rtl.Sm0.n551.eq_1 i r
  have h19 := Rtl.Sm0.w_autopull_refill.eq_1 i r
  have h20 := Rtl.Sm0.n4025.eq_1 i r
  have h21 := Rtl.Sm0.n1906.eq_1 i r
  have h22 := Rtl.Sm0.n1914.eq_1 i r
  have h23 := Rtl.Sm0.n747.eq_1 i r
  have h24 := Rtl.Sm0.n748.eq_1 i r
  have h25 := Rtl.Sm0.n749.eq_1 i r
  have h26 := Rtl.Sm0.n1937.eq_1 i r
  have h27 := Rtl.Sm0.n1942.eq_1 i r
  have h28 := Rtl.Sm0.n2335.eq_1 i r
  have h29 := Rtl.Sm0.n2337.eq_1 i r
  have h30 := Rtl.Sm0.n3941.eq_1 i r
  have h31 := Rtl.Sm0.w_tx_pop.eq_1 i r
  bv_decide (config := { timeout := 600 })

/-- The output `u_rx_push`, which depends on 37 nets. -/
theorem out_u_rx_push (i : In) (r : Regs) : Rtl.Sm0.out_u_rx_push i r = Spec.outRxPush 0#2 i r := by
  show (Rtl.Sm0.w_rx_push i r) = _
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
  have h13 := Rtl.Sm0.n30070.eq_1 i r
  have h14 := Rtl.Sm0.n514.eq_1 i r
  have h15 := Rtl.Sm0.w_host_pop_ok.eq_1 i r
  have h16 := Rtl.Sm0.n517.eq_1 i r
  have h17 := Rtl.Sm0.w_rx_full_eff.eq_1 i r
  have h18 := Rtl.Sm0.n498.eq_1 i r
  have h19 := Rtl.Sm0.w_push_thr.eq_1 i r
  have h20 := Rtl.Sm0.n745.eq_1 i r
  have h21 := Rtl.Sm0.n746.eq_1 i r
  have h22 := Rtl.Sm0.n711.eq_1 i r
  have h23 := Rtl.Sm0.n712.eq_1 i r
  have h24 := Rtl.Sm0.n713.eq_1 i r
  have h25 := Rtl.Sm0.n714.eq_1 i r
  have h26 := Rtl.Sm0.n2957.eq_1 i r
  have h27 := Rtl.Sm0.n2165.eq_1 i r
  have h28 := Rtl.Sm0.n2203.eq_1 i r
  have h29 := Rtl.Sm0.n2207.eq_1 i r
  have h30 := Rtl.Sm0.n2280.eq_1 i r
  have h31 := Rtl.Sm0.n2282.eq_1 i r
  have h32 := Rtl.Sm0.n2961.eq_1 i r
  have h33 := Rtl.Sm0.n3030.eq_1 i r
  have h34 := Rtl.Sm0.n3032.eq_1 i r
  have h35 := Rtl.Sm0.n3932.eq_1 i r
  have h36 := Rtl.Sm0.w_rx_push.eq_1 i r
  bv_decide (config := { timeout := 600 })

/-- The output `u_tx_push`, which depends on 35 nets. -/
theorem out_u_tx_push (i : In) (r : Regs) : Rtl.Sm0.out_u_tx_push i r = Spec.outTxPush 0#2 i r := by
  show (Rtl.Sm0.w_host_push_ok i r) = _
  simp only [rtl_spec]
  have h0 := Rtl.Sm0.w_instr_o.eq_1 i r
  have h1 := Rtl.Sm0.n520.eq_1 i r
  have h2 := Rtl.Sm0.n521.eq_1 i r
  have h3 := Rtl.Sm0.w_tick.eq_1 i r
  have h4 := Rtl.Sm0.n523.eq_1 i r
  have h5 := Rtl.Sm0.n524.eq_1 i r
  have h6 := Rtl.Sm0.n525.eq_1 i r
  have h7 := Rtl.Sm0.n526.eq_1 i r
  have h8 := Rtl.Sm0.w_executing.eq_1 i r
  have h9 := Rtl.Sm0.n39330.eq_1 i r
  have h10 := Rtl.Sm0.n545.eq_1 i r
  have h11 := Rtl.Sm0.n546.eq_1 i r
  have h12 := Rtl.Sm0.n547.eq_1 i r
  have h13 := Rtl.Sm0.n548.eq_1 i r
  have h14 := Rtl.Sm0.n500.eq_1 i r
  have h15 := Rtl.Sm0.w_pull_thr.eq_1 i r
  have h16 := Rtl.Sm0.n549.eq_1 i r
  have h17 := Rtl.Sm0.n550.eq_1 i r
  have h18 := Rtl.Sm0.n551.eq_1 i r
  have h19 := Rtl.Sm0.w_autopull_refill.eq_1 i r
  have h20 := Rtl.Sm0.n511.eq_1 i r
  have h21 := Rtl.Sm0.n4025.eq_1 i r
  have h22 := Rtl.Sm0.n1906.eq_1 i r
  have h23 := Rtl.Sm0.n1914.eq_1 i r
  have h24 := Rtl.Sm0.n747.eq_1 i r
  have h25 := Rtl.Sm0.n748.eq_1 i r
  have h26 := Rtl.Sm0.n749.eq_1 i r
  have h27 := Rtl.Sm0.n1937.eq_1 i r
  have h28 := Rtl.Sm0.n1942.eq_1 i r
  have h29 := Rtl.Sm0.n2335.eq_1 i r
  have h30 := Rtl.Sm0.n2337.eq_1 i r
  have h31 := Rtl.Sm0.n3941.eq_1 i r
  have h32 := Rtl.Sm0.w_tx_pop.eq_1 i r
  have h33 := Rtl.Sm0.n512.eq_1 i r
  have h34 := Rtl.Sm0.w_host_push_ok.eq_1 i r
  bv_decide (config := { timeout := 600 })

/-- The output `u_rx_pop`, which depends on 2 nets. -/
theorem out_u_rx_pop (i : In) (r : Regs) : Rtl.Sm0.out_u_rx_pop i r = Spec.outRxPop 0#2 i r := by
  show (Rtl.Sm0.w_host_pop_ok i r) = _
  simp only [rtl_spec]
  have h0 := Rtl.Sm0.n514.eq_1 i r
  have h1 := Rtl.Sm0.w_host_pop_ok.eq_1 i r
  bv_decide (config := { timeout := 600 })

/-- The output `rxf_rdata`, which depends on 1 nets. -/
theorem out_rxf_rdata (i : In) (r : Regs) : Rtl.Sm0.out_rxf_rdata i r = Spec.outRxfData 0#2 i r := by
  show (Rtl.Sm0.w_rxf_rdata i r) = _
  simp only [rtl_spec]
  have h0 := Rtl.Sm0.w_rxf_rdata.eq_1 i r
  simp_all

/-- The output `instr_o`, which depends on 1 nets. -/
theorem out_instr_o (i : In) (r : Regs) : Rtl.Sm0.out_instr_o i r = Spec.outInstr 0#2 i r := by
  show (Rtl.Sm0.w_instr_o i r) = _
  simp only [rtl_spec]
  have h0 := Rtl.Sm0.w_instr_o.eq_1 i r
  bv_decide (config := { timeout := 600 })

/-- The output `irq_o`, which depends on 38 nets. -/
theorem out_irq_o (i : In) (r : Regs) : Rtl.Sm0.out_irq_o i r = Spec.outIrq 0#2 i r := by
  show (Rtl.Sm0.w_irq_o i r) = _
  simp only [rtl_spec]
  have h0 := Rtl.Sm0.w_instr_o.eq_1 i r
  have h1 := Rtl.Sm0.n520.eq_1 i r
  have h2 := Rtl.Sm0.n521.eq_1 i r
  have h3 := Rtl.Sm0.w_tick.eq_1 i r
  have h4 := Rtl.Sm0.n523.eq_1 i r
  have h5 := Rtl.Sm0.n524.eq_1 i r
  have h6 := Rtl.Sm0.n525.eq_1 i r
  have h7 := Rtl.Sm0.n526.eq_1 i r
  have h8 := Rtl.Sm0.w_executing.eq_1 i r
  have h9 := Rtl.Sm0.n686.eq_1 i r
  have h10 := Rtl.Sm0.n691.eq_1 i r
  have h11 := Rtl.Sm0.n692.eq_1 i r
  have h12 := Rtl.Sm0.n693.eq_1 i r
  have h13 := Rtl.Sm0.n694.eq_1 i r
  have h14 := Rtl.Sm0.n38980.eq_1 i r
  have h15 := Rtl.Sm0.n38910.eq_1 i r
  have h16 := Rtl.Sm0.n687.eq_1 i r
  have h17 := Rtl.Sm0.n688.eq_1 i r
  have h18 := Rtl.Sm0.n696.eq_1 i r
  have h19 := Rtl.Sm0.n697.eq_1 i r
  have h20 := Rtl.Sm0.n776.eq_1 i r
  have h21 := Rtl.Sm0.n1105.eq_1 i r
  have h22 := Rtl.Sm0.n1112.eq_1 i r
  have h23 := Rtl.Sm0.n1155.eq_1 i r
  have h24 := Rtl.Sm0.n1160.eq_1 i r
  have h25 := Rtl.Sm0.n1179.eq_1 i r
  have h26 := Rtl.Sm0.n1181.eq_1 i r
  have h27 := Rtl.Sm0.n3140.eq_1 i r
  have h28 := Rtl.Sm0.n33620.eq_1 i r
  have h29 := Rtl.Sm0.n3145.eq_1 i r
  have h30 := Rtl.Sm0.n3147.eq_1 i r
  have h31 := Rtl.Sm0.n3214.eq_1 i r
  have h32 := Rtl.Sm0.n3216.eq_1 i r
  have h33 := Rtl.Sm0.n3218.eq_1 i r
  have h34 := Rtl.Sm0.n3361.eq_1 i r
  have h35 := Rtl.Sm0.n3363.eq_1 i r
  have h36 := Rtl.Sm0.n3973.eq_1 i r
  have h37 := Rtl.Sm0.w_irq_o.eq_1 i r
  bv_decide (config := { timeout := 600 })

end Rtl.Sm0Eq
