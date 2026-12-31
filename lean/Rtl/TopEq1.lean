import Std.Tactic.BVDecide
import Rtl.Top
set_option linter.all false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-!
# What the top module does, register by register (2 of 4)

`Rtl.Top` is the netlist of the top module, which has the program memory, the settings and the pins,
and wires the SPI port and the three state machines together. A theorem `next_x` says in readable
words what the register `x` holds after a clock, and a theorem `o_x` what the output `x` is. The
inputs of the state machines are outputs here, too. The theorems are spread over 4 files, so that
Lean can check them in parallel. `Rtl/ChipC.lean` and the files after it put them together.

Written by `tools/rtl/mktop.py`.
-/

namespace Rtl.TopEq
open Rtl.Top (In Regs)

/-- The register `cfg_execctrl_0` after a clock. -/
theorem next_cfg_execctrl_0 (i : In) (r : Regs) : (Top.next i r).cfg_execctrl_0 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 33#7 then i.u_spi_wdata.extractLsb' 0 21 else r.cfg_execctrl_0) := by
  show (Top.n14087 i r) = _
  have h0 := Top.w_a_sm.eq_1 i r
  have h1 := Top.n146990.eq_1 i r
  have h2 := Top.n157280.eq_1 i r
  have h3 := Top.n3343.eq_1 i r
  have h4 := Top.w_a_sm_built.eq_1 i r
  have h5 := Top.n3344.eq_1 i r
  have h6 := Top.n3328.eq_1 i r
  have h7 := Top.n14085.eq_1 i r
  have h8 := Top.n14087.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `cfg_clkdiv_1` after a clock. -/
theorem next_cfg_clkdiv_1 (i : In) (r : Regs) : (Top.next i r).cfg_clkdiv_1 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 40#7 then i.u_spi_wdata.extractLsb' 0 16 else r.cfg_clkdiv_1) := by
  show (Top.n14065 i r) = _
  have h0 := Top.w_a_sm.eq_1 i r
  have h1 := Top.n146980.eq_1 i r
  have h2 := Top.n148090.eq_1 i r
  have h3 := Top.n3343.eq_1 i r
  have h4 := Top.w_a_sm_built.eq_1 i r
  have h5 := Top.n3344.eq_1 i r
  have h6 := Top.n3334.eq_1 i r
  have h7 := Top.n14063.eq_1 i r
  have h8 := Top.n14065.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `cfg_crcpoly_1` after a clock. -/
theorem next_cfg_crcpoly_1 (i : In) (r : Regs) : (Top.next i r).cfg_crcpoly_1 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 46#7 then i.u_spi_wdata else r.cfg_crcpoly_1) := by
  show (Top.n14039 i r) = _
  have h0 := Top.w_a_sm.eq_1 i r
  have h1 := Top.n146980.eq_1 i r
  have h2 := Top.n147490.eq_1 i r
  have h3 := Top.n3343.eq_1 i r
  have h4 := Top.w_a_sm_built.eq_1 i r
  have h5 := Top.n3344.eq_1 i r
  have h6 := Top.n3334.eq_1 i r
  have h7 := Top.n14037.eq_1 i r
  have h8 := Top.n14039.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `cfg_pinctrl_2` after a clock. -/
theorem next_cfg_pinctrl_2 (i : In) (r : Regs) : (Top.next i r).cfg_pinctrl_2 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 53#7 then i.u_spi_wdata else r.cfg_pinctrl_2) := by
  show (Top.n14014 i r) = _
  have h0 := Top.w_a_sm.eq_1 i r
  have h1 := Top.n146970.eq_1 i r
  have h2 := Top.n147500.eq_1 i r
  have h3 := Top.n3343.eq_1 i r
  have h4 := Top.w_a_sm_built.eq_1 i r
  have h5 := Top.n3344.eq_1 i r
  have h6 := Top.n3340.eq_1 i r
  have h7 := Top.n14012.eq_1 i r
  have h8 := Top.n14014.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `cfg_shiftctrl_3` after a clock. -/
theorem next_cfg_shiftctrl_3 (i : In) (r : Regs) : (Top.next i r).cfg_shiftctrl_3 = (r.cfg_shiftctrl_3) := by
  show (Top.n13990 i r) = _
  have h0 := Top.w_a_sm.eq_1 i r
  have h1 := Top.n147530.eq_1 i r
  have h2 := Top.n3343.eq_1 i r
  have h3 := Top.w_a_sm_built.eq_1 i r
  have h4 := Top.n3344.eq_1 i r
  have h5 := Top.n146960.eq_1 i r
  have h6 := Top.n3346.eq_1 i r
  have h7 := Top.n13988.eq_1 i r
  have h8 := Top.n13990.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `imem_1` after a clock. -/
theorem next_imem_1 (i : In) (r : Regs) : (Top.next i r).imem_1 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 65#7 then i.u_spi_wdata.extractLsb' 0 16 else r.imem_1) := by
  show (Top.n14157 i r) = _
  have h0 := Top.n2673.eq_1 i r
  have h1 := Top.w_a_imem.eq_1 i r
  have h2 := Top.n3171.eq_1 i r
  have h3 := Top.n3320.eq_1 i r
  have h4 := Top.n3172.eq_1 i r
  have h5 := Top.n14157.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `imem_5` after a clock. -/
theorem next_imem_5 (i : In) (r : Regs) : (Top.next i r).imem_5 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 69#7 then i.u_spi_wdata.extractLsb' 0 16 else r.imem_5) := by
  show (Top.n14149 i r) = _
  have h0 := Top.n2673.eq_1 i r
  have h1 := Top.w_a_imem.eq_1 i r
  have h2 := Top.n3191.eq_1 i r
  have h3 := Top.n3320.eq_1 i r
  have h4 := Top.n3192.eq_1 i r
  have h5 := Top.n14149.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `imem_9` after a clock. -/
theorem next_imem_9 (i : In) (r : Regs) : (Top.next i r).imem_9 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 73#7 then i.u_spi_wdata.extractLsb' 0 16 else r.imem_9) := by
  show (Top.n14141 i r) = _
  have h0 := Top.n2673.eq_1 i r
  have h1 := Top.w_a_imem.eq_1 i r
  have h2 := Top.n3211.eq_1 i r
  have h3 := Top.n3320.eq_1 i r
  have h4 := Top.n3212.eq_1 i r
  have h5 := Top.n14141.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `imem_13` after a clock. -/
theorem next_imem_13 (i : In) (r : Regs) : (Top.next i r).imem_13 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 77#7 then i.u_spi_wdata.extractLsb' 0 16 else r.imem_13) := by
  show (Top.n14133 i r) = _
  have h0 := Top.n2673.eq_1 i r
  have h1 := Top.w_a_imem.eq_1 i r
  have h2 := Top.n3231.eq_1 i r
  have h3 := Top.n3320.eq_1 i r
  have h4 := Top.n3232.eq_1 i r
  have h5 := Top.n14133.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `imem_17` after a clock. -/
theorem next_imem_17 (i : In) (r : Regs) : (Top.next i r).imem_17 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 81#7 then i.u_spi_wdata.extractLsb' 0 16 else r.imem_17) := by
  show (Top.n14125 i r) = _
  have h0 := Top.n2673.eq_1 i r
  have h1 := Top.w_a_imem.eq_1 i r
  have h2 := Top.n3251.eq_1 i r
  have h3 := Top.n3320.eq_1 i r
  have h4 := Top.n3252.eq_1 i r
  have h5 := Top.n14125.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `imem_21` after a clock. -/
theorem next_imem_21 (i : In) (r : Regs) : (Top.next i r).imem_21 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 85#7 then i.u_spi_wdata.extractLsb' 0 16 else r.imem_21) := by
  show (Top.n14117 i r) = _
  have h0 := Top.n2673.eq_1 i r
  have h1 := Top.w_a_imem.eq_1 i r
  have h2 := Top.n3271.eq_1 i r
  have h3 := Top.n3320.eq_1 i r
  have h4 := Top.n3272.eq_1 i r
  have h5 := Top.n14117.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `imem_25` after a clock. -/
theorem next_imem_25 (i : In) (r : Regs) : (Top.next i r).imem_25 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 89#7 then i.u_spi_wdata.extractLsb' 0 16 else r.imem_25) := by
  show (Top.n14109 i r) = _
  have h0 := Top.n2673.eq_1 i r
  have h1 := Top.w_a_imem.eq_1 i r
  have h2 := Top.n3291.eq_1 i r
  have h3 := Top.n3320.eq_1 i r
  have h4 := Top.n3292.eq_1 i r
  have h5 := Top.n14109.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `imem_29` after a clock. -/
theorem next_imem_29 (i : In) (r : Regs) : (Top.next i r).imem_29 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 93#7 then i.u_spi_wdata.extractLsb' 0 16 else r.imem_29) := by
  show (Top.n14101 i r) = _
  have h0 := Top.n2673.eq_1 i r
  have h1 := Top.w_a_imem.eq_1 i r
  have h2 := Top.n3311.eq_1 i r
  have h3 := Top.n3320.eq_1 i r
  have h4 := Top.n3312.eq_1 i r
  have h5 := Top.n14101.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `pins_dir` after a clock. -/
theorem next_pins_dir (i : In) (r : Regs) : (Top.next i r).pins_dir = (i.sm_2_u_sm_pins_dir_o.extractLsb' 0 8) := by
  show (i.sm_2_u_sm_pins_dir_o.extractLsb' 0 8) = _
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `out_inv` after a clock. -/
theorem next_out_inv (i : In) (r : Regs) : (Top.next i r).out_inv = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 10#7 then i.u_spi_wdata.extractLsb' 0 15 else r.out_inv) := by
  show (Top.n14173 i r) = _
  have h0 := Top.w_a_outinv.eq_1 i r
  have h1 := Top.n14171.eq_1 i r
  have h2 := Top.n14173.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The input `restart` of state machine 0. -/
theorem o_sm_0_u_sm_restart (i : In) (r : Regs) : Top.out_sm_0_u_sm_restart i r = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 0#7 then i.u_spi_wdata.extractLsb' 4 1 else 0#1) := by
  unfold Top.out_sm_0_u_sm_restart
  have h0 := Top.w_a_ctrl.eq_1 i r
  have h1 := Top.n2681.eq_1 i r
  have h2 := Top.w_restart_v.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The input `host_exec_we` of state machine 0. -/
theorem o_sm_0_u_sm_host_exec_we (i : In) (r : Regs) : Top.out_sm_0_u_sm_host_exec_we i r = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 36#7 then 1#1 else 0#1) := by
  unfold Top.out_sm_0_u_sm_host_exec_we
  have h0 := Top.w_a_sm.eq_1 i r
  have h1 := Top.n3144.eq_1 i r
  have h2 := Top.n146990.eq_1 i r
  have h3 := Top.n3088.eq_1 i r
  have h4 := Top.n152650.eq_1 i r
  have h5 := Top.n3080.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The input `imem_data` of state machine 0. -/
theorem o_sm_0_u_sm_imem_data (i : In) (r : Regs) : Top.out_sm_0_u_sm_imem_data i r = (if i.sm_0_u_sm_imem_addr = 0#5 then r.imem_0 else if i.sm_0_u_sm_imem_addr = 1#5 then r.imem_1 else if i.sm_0_u_sm_imem_addr = 2#5 then r.imem_2 else if i.sm_0_u_sm_imem_addr = 3#5 then r.imem_3 else if i.sm_0_u_sm_imem_addr = 4#5 then r.imem_4 else if i.sm_0_u_sm_imem_addr = 5#5 then r.imem_5 else if i.sm_0_u_sm_imem_addr = 6#5 then r.imem_6 else if i.sm_0_u_sm_imem_addr = 7#5 then r.imem_7 else if i.sm_0_u_sm_imem_addr = 8#5 then r.imem_8 else if i.sm_0_u_sm_imem_addr = 9#5 then r.imem_9 else if i.sm_0_u_sm_imem_addr = 10#5 then r.imem_10 else if i.sm_0_u_sm_imem_addr = 11#5 then r.imem_11 else if i.sm_0_u_sm_imem_addr = 12#5 then r.imem_12 else if i.sm_0_u_sm_imem_addr = 13#5 then r.imem_13 else if i.sm_0_u_sm_imem_addr = 14#5 then r.imem_14 else if i.sm_0_u_sm_imem_addr = 15#5 then r.imem_15 else if i.sm_0_u_sm_imem_addr = 16#5 then r.imem_16 else if i.sm_0_u_sm_imem_addr = 17#5 then r.imem_17 else if i.sm_0_u_sm_imem_addr = 18#5 then r.imem_18 else if i.sm_0_u_sm_imem_addr = 19#5 then r.imem_19 else if i.sm_0_u_sm_imem_addr = 20#5 then r.imem_20 else if i.sm_0_u_sm_imem_addr = 21#5 then r.imem_21 else if i.sm_0_u_sm_imem_addr = 22#5 then r.imem_22 else if i.sm_0_u_sm_imem_addr = 23#5 then r.imem_23 else if i.sm_0_u_sm_imem_addr = 24#5 then r.imem_24 else if i.sm_0_u_sm_imem_addr = 25#5 then r.imem_25 else if i.sm_0_u_sm_imem_addr = 26#5 then r.imem_26 else if i.sm_0_u_sm_imem_addr = 27#5 then r.imem_27 else if i.sm_0_u_sm_imem_addr = 28#5 then r.imem_28 else if i.sm_0_u_sm_imem_addr = 29#5 then r.imem_29 else if i.sm_0_u_sm_imem_addr = 30#5 then r.imem_30 else r.imem_31) := by
  unfold Top.out_sm_0_u_sm_imem_data
  have h0 := Top.n139450.eq_1 i r
  have h1 := Top.n139460.eq_1 i r
  have h2 := Top.n139470.eq_1 i r
  have h3 := Top.n139480.eq_1 i r
  have h4 := Top.n139490.eq_1 i r
  have h5 := Top.n139500.eq_1 i r
  have h6 := Top.n139510.eq_1 i r
  have h7 := Top.n139520.eq_1 i r
  have h8 := Top.n139530.eq_1 i r
  have h9 := Top.n139540.eq_1 i r
  have h10 := Top.n139550.eq_1 i r
  have h11 := Top.n139560.eq_1 i r
  have h12 := Top.n139570.eq_1 i r
  have h13 := Top.n139580.eq_1 i r
  have h14 := Top.n139590.eq_1 i r
  have h15 := Top.n139600.eq_1 i r
  have h16 := Top.n139610.eq_1 i r
  have h17 := Top.n139620.eq_1 i r
  have h18 := Top.n139630.eq_1 i r
  have h19 := Top.n139640.eq_1 i r
  have h20 := Top.n139650.eq_1 i r
  have h21 := Top.n139660.eq_1 i r
  have h22 := Top.n139670.eq_1 i r
  have h23 := Top.n139680.eq_1 i r
  have h24 := Top.n139690.eq_1 i r
  have h25 := Top.n139700.eq_1 i r
  have h26 := Top.n139710.eq_1 i r
  have h27 := Top.n139720.eq_1 i r
  have h28 := Top.n139730.eq_1 i r
  have h29 := Top.n139740.eq_1 i r
  have h30 := Top.n139750.eq_1 i r
  have h31 := Top.n139760.eq_1 i r
  have h32 := Top.w_imem_data_0.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The input `fdebug_clr` of state machine 1. -/
theorem o_sm_1_u_sm_fdebug_clr (i : In) (r : Regs) : Top.out_sm_1_u_sm_fdebug_clr i r = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 2#7 then i.u_spi_wdata.extractLsb' 25 1 ++ i.u_spi_wdata.extractLsb' 17 1 ++ i.u_spi_wdata.extractLsb' 9 1 ++ i.u_spi_wdata.extractLsb' 1 1 else 0#4) := by
  unfold Top.out_sm_1_u_sm_fdebug_clr
  have h0 := Top.w_a_fdebug.eq_1 i r
  have h1 := Top.n3161.eq_1 i r
  have h2 := Top.n3131.eq_1 i r
  have h3 := Top.n3133.eq_1 i r
  have h4 := Top.n3127.eq_1 i r
  have h5 := Top.n3129.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The input `txf_we` of state machine 1. -/
theorem o_sm_1_u_sm_txf_we (i : In) (r : Regs) : Top.out_sm_1_u_sm_txf_we i r = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 17#7 then 1#1 else 0#1) := by
  unfold Top.out_sm_1_u_sm_txf_we
  have h0 := Top.w_a_txf.eq_1 i r
  have h1 := Top.n3149.eq_1 i r
  have h2 := Top.n167750.eq_1 i r
  have h3 := Top.n3122.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The input `restart` of state machine 2. -/
theorem o_sm_2_u_sm_restart (i : In) (r : Regs) : Top.out_sm_2_u_sm_restart i r = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 0#7 then i.u_spi_wdata.extractLsb' 6 1 else 0#1) := by
  unfold Top.out_sm_2_u_sm_restart
  have h0 := Top.w_a_ctrl.eq_1 i r
  have h1 := Top.n2681.eq_1 i r
  have h2 := Top.w_restart_v.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The input `host_exec_we` of state machine 2. -/
theorem o_sm_2_u_sm_host_exec_we (i : In) (r : Regs) : Top.out_sm_2_u_sm_host_exec_we i r = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 52#7 then 1#1 else 0#1) := by
  unfold Top.out_sm_2_u_sm_host_exec_we
  have h0 := Top.w_a_sm.eq_1 i r
  have h1 := Top.n3144.eq_1 i r
  have h2 := Top.n152650.eq_1 i r
  have h3 := Top.n146970.eq_1 i r
  have h4 := Top.n3146.eq_1 i r
  have h5 := Top.n3138.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The input `imem_data` of state machine 2. -/
theorem o_sm_2_u_sm_imem_data (i : In) (r : Regs) : Top.out_sm_2_u_sm_imem_data i r = (if i.sm_2_u_sm_imem_addr = 0#5 then r.imem_0 else if i.sm_2_u_sm_imem_addr = 1#5 then r.imem_1 else if i.sm_2_u_sm_imem_addr = 2#5 then r.imem_2 else if i.sm_2_u_sm_imem_addr = 3#5 then r.imem_3 else if i.sm_2_u_sm_imem_addr = 4#5 then r.imem_4 else if i.sm_2_u_sm_imem_addr = 5#5 then r.imem_5 else if i.sm_2_u_sm_imem_addr = 6#5 then r.imem_6 else if i.sm_2_u_sm_imem_addr = 7#5 then r.imem_7 else if i.sm_2_u_sm_imem_addr = 8#5 then r.imem_8 else if i.sm_2_u_sm_imem_addr = 9#5 then r.imem_9 else if i.sm_2_u_sm_imem_addr = 10#5 then r.imem_10 else if i.sm_2_u_sm_imem_addr = 11#5 then r.imem_11 else if i.sm_2_u_sm_imem_addr = 12#5 then r.imem_12 else if i.sm_2_u_sm_imem_addr = 13#5 then r.imem_13 else if i.sm_2_u_sm_imem_addr = 14#5 then r.imem_14 else if i.sm_2_u_sm_imem_addr = 15#5 then r.imem_15 else if i.sm_2_u_sm_imem_addr = 16#5 then r.imem_16 else if i.sm_2_u_sm_imem_addr = 17#5 then r.imem_17 else if i.sm_2_u_sm_imem_addr = 18#5 then r.imem_18 else if i.sm_2_u_sm_imem_addr = 19#5 then r.imem_19 else if i.sm_2_u_sm_imem_addr = 20#5 then r.imem_20 else if i.sm_2_u_sm_imem_addr = 21#5 then r.imem_21 else if i.sm_2_u_sm_imem_addr = 22#5 then r.imem_22 else if i.sm_2_u_sm_imem_addr = 23#5 then r.imem_23 else if i.sm_2_u_sm_imem_addr = 24#5 then r.imem_24 else if i.sm_2_u_sm_imem_addr = 25#5 then r.imem_25 else if i.sm_2_u_sm_imem_addr = 26#5 then r.imem_26 else if i.sm_2_u_sm_imem_addr = 27#5 then r.imem_27 else if i.sm_2_u_sm_imem_addr = 28#5 then r.imem_28 else if i.sm_2_u_sm_imem_addr = 29#5 then r.imem_29 else if i.sm_2_u_sm_imem_addr = 30#5 then r.imem_30 else r.imem_31) := by
  unfold Top.out_sm_2_u_sm_imem_data
  have h0 := Top.n138790.eq_1 i r
  have h1 := Top.n138800.eq_1 i r
  have h2 := Top.n138810.eq_1 i r
  have h3 := Top.n138820.eq_1 i r
  have h4 := Top.n138830.eq_1 i r
  have h5 := Top.n138840.eq_1 i r
  have h6 := Top.n138850.eq_1 i r
  have h7 := Top.n138860.eq_1 i r
  have h8 := Top.n138870.eq_1 i r
  have h9 := Top.n138880.eq_1 i r
  have h10 := Top.n138890.eq_1 i r
  have h11 := Top.n138900.eq_1 i r
  have h12 := Top.n138910.eq_1 i r
  have h13 := Top.n138920.eq_1 i r
  have h14 := Top.n138930.eq_1 i r
  have h15 := Top.n138940.eq_1 i r
  have h16 := Top.n138950.eq_1 i r
  have h17 := Top.n138960.eq_1 i r
  have h18 := Top.n138970.eq_1 i r
  have h19 := Top.n138980.eq_1 i r
  have h20 := Top.n138990.eq_1 i r
  have h21 := Top.n139000.eq_1 i r
  have h22 := Top.n139010.eq_1 i r
  have h23 := Top.n139020.eq_1 i r
  have h24 := Top.n139030.eq_1 i r
  have h25 := Top.n139040.eq_1 i r
  have h26 := Top.n139050.eq_1 i r
  have h27 := Top.n139060.eq_1 i r
  have h28 := Top.n139070.eq_1 i r
  have h29 := Top.n139080.eq_1 i r
  have h30 := Top.n139090.eq_1 i r
  have h31 := Top.n139100.eq_1 i r
  have h32 := Top.w_imem_data_2.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The output `uo_out`. -/
theorem o_uo_out (i : In) (r : Regs) : Top.out_uo_out i r = ((r.pins_out.extractLsb' 8 7 ^^^ r.out_inv.extractLsb' 8 7) ++ i.u_spi_miso) := by
  unfold Top.out_uo_out
  have h0 := Top.n3074.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

end Rtl.TopEq
