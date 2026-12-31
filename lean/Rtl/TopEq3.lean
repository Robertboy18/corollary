import Std.Tactic.BVDecide
import Rtl.Top
set_option linter.all false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-!
# What the top module does, register by register (4 of 4)

`Rtl.Top` is the netlist of the top module, which has the program memory, the settings and the pins,
and wires the SPI port and the three state machines together. A theorem `next_x` says in readable
words what the register `x` holds after a clock, and a theorem `o_x` what the output `x` is. The
inputs of the state machines are outputs here, too. The theorems are spread over 4 files, so that
Lean can check them in parallel. `Rtl/ChipC.lean` and the files after it put them together.

Written by `tools/rtl/mktop.py`.
-/

namespace Rtl.TopEq
open Rtl.Top (In Regs)

/-- The register `cfg_pinctrl_0` after a clock. -/
theorem next_cfg_pinctrl_0 (i : In) (r : Regs) : (Top.next i r).cfg_pinctrl_0 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 37#7 then i.u_spi_wdata else r.cfg_pinctrl_0) := by
  show (Top.n14074 i r) = _
  have h0 := Top.w_a_sm.eq_1 i r
  have h1 := Top.n146990.eq_1 i r
  have h2 := Top.n147500.eq_1 i r
  have h3 := Top.n3343.eq_1 i r
  have h4 := Top.w_a_sm_built.eq_1 i r
  have h5 := Top.n3344.eq_1 i r
  have h6 := Top.n3328.eq_1 i r
  have h7 := Top.n14072.eq_1 i r
  have h8 := Top.n14074.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `cfg_shiftctrl_1` after a clock. -/
theorem next_cfg_shiftctrl_1 (i : In) (r : Regs) : (Top.next i r).cfg_shiftctrl_1 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 42#7 then i.u_spi_wdata.extractLsb' 0 17 else r.cfg_shiftctrl_1) := by
  show (Top.n14050 i r) = _
  have h0 := Top.w_a_sm.eq_1 i r
  have h1 := Top.n146980.eq_1 i r
  have h2 := Top.n147530.eq_1 i r
  have h3 := Top.n3343.eq_1 i r
  have h4 := Top.w_a_sm_built.eq_1 i r
  have h5 := Top.n3344.eq_1 i r
  have h6 := Top.n3334.eq_1 i r
  have h7 := Top.n14048.eq_1 i r
  have h8 := Top.n14050.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `cfg_execctrl_2` after a clock. -/
theorem next_cfg_execctrl_2 (i : In) (r : Regs) : (Top.next i r).cfg_execctrl_2 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 49#7 then i.u_spi_wdata.extractLsb' 0 21 else r.cfg_execctrl_2) := by
  show (Top.n14027 i r) = _
  have h0 := Top.w_a_sm.eq_1 i r
  have h1 := Top.n146970.eq_1 i r
  have h2 := Top.n157280.eq_1 i r
  have h3 := Top.n3343.eq_1 i r
  have h4 := Top.w_a_sm_built.eq_1 i r
  have h5 := Top.n3344.eq_1 i r
  have h6 := Top.n3340.eq_1 i r
  have h7 := Top.n14025.eq_1 i r
  have h8 := Top.n14027.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `cfg_clkdiv_3` after a clock. -/
theorem next_cfg_clkdiv_3 (i : In) (r : Regs) : (Top.next i r).cfg_clkdiv_3 = (r.cfg_clkdiv_3) := by
  show (Top.n14005 i r) = _
  have h0 := Top.w_a_sm.eq_1 i r
  have h1 := Top.n148090.eq_1 i r
  have h2 := Top.n3343.eq_1 i r
  have h3 := Top.w_a_sm_built.eq_1 i r
  have h4 := Top.n3344.eq_1 i r
  have h5 := Top.n146960.eq_1 i r
  have h6 := Top.n3346.eq_1 i r
  have h7 := Top.n14003.eq_1 i r
  have h8 := Top.n14005.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `cfg_crcpoly_3` after a clock. -/
theorem next_cfg_crcpoly_3 (i : In) (r : Regs) : (Top.next i r).cfg_crcpoly_3 = (r.cfg_crcpoly_3) := by
  show (Top.n13979 i r) = _
  have h0 := Top.w_a_sm.eq_1 i r
  have h1 := Top.n147490.eq_1 i r
  have h2 := Top.n3343.eq_1 i r
  have h3 := Top.w_a_sm_built.eq_1 i r
  have h4 := Top.n3344.eq_1 i r
  have h5 := Top.n146960.eq_1 i r
  have h6 := Top.n3346.eq_1 i r
  have h7 := Top.n13977.eq_1 i r
  have h8 := Top.n13979.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `imem_3` after a clock. -/
theorem next_imem_3 (i : In) (r : Regs) : (Top.next i r).imem_3 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 67#7 then i.u_spi_wdata.extractLsb' 0 16 else r.imem_3) := by
  show (Top.n14153 i r) = _
  have h0 := Top.n2673.eq_1 i r
  have h1 := Top.w_a_imem.eq_1 i r
  have h2 := Top.n3181.eq_1 i r
  have h3 := Top.n3320.eq_1 i r
  have h4 := Top.n3182.eq_1 i r
  have h5 := Top.n14153.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `imem_7` after a clock. -/
theorem next_imem_7 (i : In) (r : Regs) : (Top.next i r).imem_7 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 71#7 then i.u_spi_wdata.extractLsb' 0 16 else r.imem_7) := by
  show (Top.n14145 i r) = _
  have h0 := Top.n2673.eq_1 i r
  have h1 := Top.w_a_imem.eq_1 i r
  have h2 := Top.n3201.eq_1 i r
  have h3 := Top.n3320.eq_1 i r
  have h4 := Top.n3202.eq_1 i r
  have h5 := Top.n14145.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `imem_11` after a clock. -/
theorem next_imem_11 (i : In) (r : Regs) : (Top.next i r).imem_11 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 75#7 then i.u_spi_wdata.extractLsb' 0 16 else r.imem_11) := by
  show (Top.n14137 i r) = _
  have h0 := Top.n2673.eq_1 i r
  have h1 := Top.w_a_imem.eq_1 i r
  have h2 := Top.n3221.eq_1 i r
  have h3 := Top.n3320.eq_1 i r
  have h4 := Top.n3222.eq_1 i r
  have h5 := Top.n14137.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `imem_15` after a clock. -/
theorem next_imem_15 (i : In) (r : Regs) : (Top.next i r).imem_15 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 79#7 then i.u_spi_wdata.extractLsb' 0 16 else r.imem_15) := by
  show (Top.n14129 i r) = _
  have h0 := Top.n2673.eq_1 i r
  have h1 := Top.w_a_imem.eq_1 i r
  have h2 := Top.n3241.eq_1 i r
  have h3 := Top.n3320.eq_1 i r
  have h4 := Top.n3242.eq_1 i r
  have h5 := Top.n14129.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `imem_19` after a clock. -/
theorem next_imem_19 (i : In) (r : Regs) : (Top.next i r).imem_19 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 83#7 then i.u_spi_wdata.extractLsb' 0 16 else r.imem_19) := by
  show (Top.n14121 i r) = _
  have h0 := Top.n2673.eq_1 i r
  have h1 := Top.w_a_imem.eq_1 i r
  have h2 := Top.n3261.eq_1 i r
  have h3 := Top.n3320.eq_1 i r
  have h4 := Top.n3262.eq_1 i r
  have h5 := Top.n14121.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `imem_23` after a clock. -/
theorem next_imem_23 (i : In) (r : Regs) : (Top.next i r).imem_23 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 87#7 then i.u_spi_wdata.extractLsb' 0 16 else r.imem_23) := by
  show (Top.n14113 i r) = _
  have h0 := Top.n2673.eq_1 i r
  have h1 := Top.w_a_imem.eq_1 i r
  have h2 := Top.n3281.eq_1 i r
  have h3 := Top.n3320.eq_1 i r
  have h4 := Top.n3282.eq_1 i r
  have h5 := Top.n14113.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `imem_27` after a clock. -/
theorem next_imem_27 (i : In) (r : Regs) : (Top.next i r).imem_27 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 91#7 then i.u_spi_wdata.extractLsb' 0 16 else r.imem_27) := by
  show (Top.n14105 i r) = _
  have h0 := Top.n2673.eq_1 i r
  have h1 := Top.w_a_imem.eq_1 i r
  have h2 := Top.n3301.eq_1 i r
  have h3 := Top.n3320.eq_1 i r
  have h4 := Top.n3302.eq_1 i r
  have h5 := Top.n14105.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `imem_31` after a clock. -/
theorem next_imem_31 (i : In) (r : Regs) : (Top.next i r).imem_31 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 95#7 then i.u_spi_wdata.extractLsb' 0 16 else r.imem_31) := by
  show (Top.n14097 i r) = _
  have h0 := Top.n2673.eq_1 i r
  have h1 := Top.w_a_imem.eq_1 i r
  have h2 := Top.n3321.eq_1 i r
  have h3 := Top.n3320.eq_1 i r
  have h4 := Top.n3322.eq_1 i r
  have h5 := Top.n14097.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `sm_enable` after a clock. -/
theorem next_sm_enable (i : In) (r : Regs) : (Top.next i r).sm_enable = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 0#7 then i.u_spi_wdata.extractLsb' 0 4 else r.sm_enable) := by
  show (Top.n14181 i r) = _
  have h0 := Top.w_a_ctrl.eq_1 i r
  have h1 := Top.n14179.eq_1 i r
  have h2 := Top.n14181.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `sync2` after a clock. -/
theorem next_sync2 (i : In) (r : Regs) : (Top.next i r).sync2 = (r.sync1) := by
  show r.sync1 = _
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The input `fdebug_clr` of state machine 0. -/
theorem o_sm_0_u_sm_fdebug_clr (i : In) (r : Regs) : Top.out_sm_0_u_sm_fdebug_clr i r = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 2#7 then i.u_spi_wdata.extractLsb' 24 1 ++ i.u_spi_wdata.extractLsb' 16 1 ++ i.u_spi_wdata.extractLsb' 8 1 ++ i.u_spi_wdata.extractLsb' 0 1 else 0#4) := by
  unfold Top.out_sm_0_u_sm_fdebug_clr
  have h0 := Top.w_a_fdebug.eq_1 i r
  have h1 := Top.n3161.eq_1 i r
  have h2 := Top.n3102.eq_1 i r
  have h3 := Top.n3104.eq_1 i r
  have h4 := Top.n3098.eq_1 i r
  have h5 := Top.n3100.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The input `txf_we` of state machine 0. -/
theorem o_sm_0_u_sm_txf_we (i : In) (r : Regs) : Top.out_sm_0_u_sm_txf_we i r = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 16#7 then 1#1 else 0#1) := by
  unfold Top.out_sm_0_u_sm_txf_we
  have h0 := Top.w_a_txf.eq_1 i r
  have h1 := Top.n3149.eq_1 i r
  have h2 := Top.n167760.eq_1 i r
  have h3 := Top.n3093.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The input `restart` of state machine 1. -/
theorem o_sm_1_u_sm_restart (i : In) (r : Regs) : Top.out_sm_1_u_sm_restart i r = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 0#7 then i.u_spi_wdata.extractLsb' 5 1 else 0#1) := by
  unfold Top.out_sm_1_u_sm_restart
  have h0 := Top.w_a_ctrl.eq_1 i r
  have h1 := Top.n2681.eq_1 i r
  have h2 := Top.w_restart_v.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The input `host_exec_we` of state machine 1. -/
theorem o_sm_1_u_sm_host_exec_we (i : In) (r : Regs) : Top.out_sm_1_u_sm_host_exec_we i r = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 44#7 then 1#1 else 0#1) := by
  unfold Top.out_sm_1_u_sm_host_exec_we
  have h0 := Top.w_a_sm.eq_1 i r
  have h1 := Top.n3144.eq_1 i r
  have h2 := Top.n152650.eq_1 i r
  have h3 := Top.n146980.eq_1 i r
  have h4 := Top.n3117.eq_1 i r
  have h5 := Top.n3109.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The input `imem_data` of state machine 1. -/
theorem o_sm_1_u_sm_imem_data (i : In) (r : Regs) : Top.out_sm_1_u_sm_imem_data i r = (if i.sm_1_u_sm_imem_addr = 0#5 then r.imem_0 else if i.sm_1_u_sm_imem_addr = 1#5 then r.imem_1 else if i.sm_1_u_sm_imem_addr = 2#5 then r.imem_2 else if i.sm_1_u_sm_imem_addr = 3#5 then r.imem_3 else if i.sm_1_u_sm_imem_addr = 4#5 then r.imem_4 else if i.sm_1_u_sm_imem_addr = 5#5 then r.imem_5 else if i.sm_1_u_sm_imem_addr = 6#5 then r.imem_6 else if i.sm_1_u_sm_imem_addr = 7#5 then r.imem_7 else if i.sm_1_u_sm_imem_addr = 8#5 then r.imem_8 else if i.sm_1_u_sm_imem_addr = 9#5 then r.imem_9 else if i.sm_1_u_sm_imem_addr = 10#5 then r.imem_10 else if i.sm_1_u_sm_imem_addr = 11#5 then r.imem_11 else if i.sm_1_u_sm_imem_addr = 12#5 then r.imem_12 else if i.sm_1_u_sm_imem_addr = 13#5 then r.imem_13 else if i.sm_1_u_sm_imem_addr = 14#5 then r.imem_14 else if i.sm_1_u_sm_imem_addr = 15#5 then r.imem_15 else if i.sm_1_u_sm_imem_addr = 16#5 then r.imem_16 else if i.sm_1_u_sm_imem_addr = 17#5 then r.imem_17 else if i.sm_1_u_sm_imem_addr = 18#5 then r.imem_18 else if i.sm_1_u_sm_imem_addr = 19#5 then r.imem_19 else if i.sm_1_u_sm_imem_addr = 20#5 then r.imem_20 else if i.sm_1_u_sm_imem_addr = 21#5 then r.imem_21 else if i.sm_1_u_sm_imem_addr = 22#5 then r.imem_22 else if i.sm_1_u_sm_imem_addr = 23#5 then r.imem_23 else if i.sm_1_u_sm_imem_addr = 24#5 then r.imem_24 else if i.sm_1_u_sm_imem_addr = 25#5 then r.imem_25 else if i.sm_1_u_sm_imem_addr = 26#5 then r.imem_26 else if i.sm_1_u_sm_imem_addr = 27#5 then r.imem_27 else if i.sm_1_u_sm_imem_addr = 28#5 then r.imem_28 else if i.sm_1_u_sm_imem_addr = 29#5 then r.imem_29 else if i.sm_1_u_sm_imem_addr = 30#5 then r.imem_30 else r.imem_31) := by
  unfold Top.out_sm_1_u_sm_imem_data
  have h0 := Top.n139120.eq_1 i r
  have h1 := Top.n139130.eq_1 i r
  have h2 := Top.n139140.eq_1 i r
  have h3 := Top.n139150.eq_1 i r
  have h4 := Top.n139160.eq_1 i r
  have h5 := Top.n139170.eq_1 i r
  have h6 := Top.n139180.eq_1 i r
  have h7 := Top.n139190.eq_1 i r
  have h8 := Top.n139200.eq_1 i r
  have h9 := Top.n139210.eq_1 i r
  have h10 := Top.n139220.eq_1 i r
  have h11 := Top.n139230.eq_1 i r
  have h12 := Top.n139240.eq_1 i r
  have h13 := Top.n139250.eq_1 i r
  have h14 := Top.n139260.eq_1 i r
  have h15 := Top.n139270.eq_1 i r
  have h16 := Top.n139280.eq_1 i r
  have h17 := Top.n139290.eq_1 i r
  have h18 := Top.n139300.eq_1 i r
  have h19 := Top.n139310.eq_1 i r
  have h20 := Top.n139320.eq_1 i r
  have h21 := Top.n139330.eq_1 i r
  have h22 := Top.n139340.eq_1 i r
  have h23 := Top.n139350.eq_1 i r
  have h24 := Top.n139360.eq_1 i r
  have h25 := Top.n139370.eq_1 i r
  have h26 := Top.n139380.eq_1 i r
  have h27 := Top.n139390.eq_1 i r
  have h28 := Top.n139400.eq_1 i r
  have h29 := Top.n139410.eq_1 i r
  have h30 := Top.n139420.eq_1 i r
  have h31 := Top.n139430.eq_1 i r
  have h32 := Top.w_imem_data_1.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The input `fdebug_clr` of state machine 2. -/
theorem o_sm_2_u_sm_fdebug_clr (i : In) (r : Regs) : Top.out_sm_2_u_sm_fdebug_clr i r = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 2#7 then i.u_spi_wdata.extractLsb' 26 1 ++ i.u_spi_wdata.extractLsb' 18 1 ++ i.u_spi_wdata.extractLsb' 10 1 ++ i.u_spi_wdata.extractLsb' 2 1 else 0#4) := by
  unfold Top.out_sm_2_u_sm_fdebug_clr
  have h0 := Top.w_a_fdebug.eq_1 i r
  have h1 := Top.n3161.eq_1 i r
  have h2 := Top.n3160.eq_1 i r
  have h3 := Top.n3162.eq_1 i r
  have h4 := Top.n3156.eq_1 i r
  have h5 := Top.n3158.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The input `txf_we` of state machine 2. -/
theorem o_sm_2_u_sm_txf_we (i : In) (r : Regs) : Top.out_sm_2_u_sm_txf_we i r = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 18#7 then 1#1 else 0#1) := by
  unfold Top.out_sm_2_u_sm_txf_we
  have h0 := Top.w_a_txf.eq_1 i r
  have h1 := Top.n3149.eq_1 i r
  have h2 := Top.n167740.eq_1 i r
  have h3 := Top.n3151.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The output `uio_out`. -/
theorem o_uio_out (i : In) (r : Regs) : Top.out_uio_out i r = (r.pins_out.extractLsb' 0 8 ^^^ r.out_inv.extractLsb' 0 8) := by
  unfold Top.out_uio_out
  have h0 := Top.w_uio_out.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

end Rtl.TopEq
