import Std.Tactic.BVDecide
import Rtl.Top
set_option linter.all false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-!
# What the top module does, register by register (3 of 4)

`Rtl.Top` is the netlist of the top module, which has the program memory, the settings and the pins,
and wires the SPI port and the three state machines together. A theorem `next_x` says in readable
words what the register `x` holds after a clock, and a theorem `o_x` what the output `x` is. The
inputs of the state machines are outputs here, too. The theorems are spread over 4 files, so that
Lean can check them in parallel. `Rtl/ChipC.lean` and the files after it put them together.

Written by `tools/rtl/mktop.py`.
-/

namespace Rtl.TopEq
open Rtl.Top (In Regs)

/-- The register `cfg_shiftctrl_0` after a clock. -/
theorem next_cfg_shiftctrl_0 (i : In) (r : Regs) : (Top.next i r).cfg_shiftctrl_0 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 34#7 then i.u_spi_wdata.extractLsb' 0 17 else r.cfg_shiftctrl_0) := by
  show (Top.n14080 i r) = _
  have h0 := Top.w_a_sm.eq_1 i r
  have h1 := Top.n146990.eq_1 i r
  have h2 := Top.n147530.eq_1 i r
  have h3 := Top.n3343.eq_1 i r
  have h4 := Top.w_a_sm_built.eq_1 i r
  have h5 := Top.n3344.eq_1 i r
  have h6 := Top.n3328.eq_1 i r
  have h7 := Top.n14078.eq_1 i r
  have h8 := Top.n14080.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `cfg_execctrl_1` after a clock. -/
theorem next_cfg_execctrl_1 (i : In) (r : Regs) : (Top.next i r).cfg_execctrl_1 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 41#7 then i.u_spi_wdata.extractLsb' 0 21 else r.cfg_execctrl_1) := by
  show (Top.n14057 i r) = _
  have h0 := Top.w_a_sm.eq_1 i r
  have h1 := Top.n146980.eq_1 i r
  have h2 := Top.n157280.eq_1 i r
  have h3 := Top.n3343.eq_1 i r
  have h4 := Top.w_a_sm_built.eq_1 i r
  have h5 := Top.n3344.eq_1 i r
  have h6 := Top.n3334.eq_1 i r
  have h7 := Top.n14055.eq_1 i r
  have h8 := Top.n14057.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `cfg_clkdiv_2` after a clock. -/
theorem next_cfg_clkdiv_2 (i : In) (r : Regs) : (Top.next i r).cfg_clkdiv_2 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 48#7 then i.u_spi_wdata.extractLsb' 0 16 else r.cfg_clkdiv_2) := by
  show (Top.n14035 i r) = _
  have h0 := Top.w_a_sm.eq_1 i r
  have h1 := Top.n146970.eq_1 i r
  have h2 := Top.n148090.eq_1 i r
  have h3 := Top.n3343.eq_1 i r
  have h4 := Top.w_a_sm_built.eq_1 i r
  have h5 := Top.n3344.eq_1 i r
  have h6 := Top.n3340.eq_1 i r
  have h7 := Top.n14033.eq_1 i r
  have h8 := Top.n14035.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `cfg_crcpoly_2` after a clock. -/
theorem next_cfg_crcpoly_2 (i : In) (r : Regs) : (Top.next i r).cfg_crcpoly_2 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 54#7 then i.u_spi_wdata else r.cfg_crcpoly_2) := by
  show (Top.n14009 i r) = _
  have h0 := Top.w_a_sm.eq_1 i r
  have h1 := Top.n146970.eq_1 i r
  have h2 := Top.n147490.eq_1 i r
  have h3 := Top.n3343.eq_1 i r
  have h4 := Top.w_a_sm_built.eq_1 i r
  have h5 := Top.n3344.eq_1 i r
  have h6 := Top.n3340.eq_1 i r
  have h7 := Top.n14007.eq_1 i r
  have h8 := Top.n14009.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `cfg_pinctrl_3` after a clock. -/
theorem next_cfg_pinctrl_3 (i : In) (r : Regs) : (Top.next i r).cfg_pinctrl_3 = (r.cfg_pinctrl_3) := by
  show (Top.n13984 i r) = _
  have h0 := Top.w_a_sm.eq_1 i r
  have h1 := Top.n147500.eq_1 i r
  have h2 := Top.n3343.eq_1 i r
  have h3 := Top.w_a_sm_built.eq_1 i r
  have h4 := Top.n3344.eq_1 i r
  have h5 := Top.n146960.eq_1 i r
  have h6 := Top.n3346.eq_1 i r
  have h7 := Top.n13982.eq_1 i r
  have h8 := Top.n13984.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `imem_2` after a clock. -/
theorem next_imem_2 (i : In) (r : Regs) : (Top.next i r).imem_2 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 66#7 then i.u_spi_wdata.extractLsb' 0 16 else r.imem_2) := by
  show (Top.n14155 i r) = _
  have h0 := Top.n2673.eq_1 i r
  have h1 := Top.w_a_imem.eq_1 i r
  have h2 := Top.n3176.eq_1 i r
  have h3 := Top.n3320.eq_1 i r
  have h4 := Top.n3177.eq_1 i r
  have h5 := Top.n14155.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `imem_6` after a clock. -/
theorem next_imem_6 (i : In) (r : Regs) : (Top.next i r).imem_6 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 70#7 then i.u_spi_wdata.extractLsb' 0 16 else r.imem_6) := by
  show (Top.n14147 i r) = _
  have h0 := Top.n2673.eq_1 i r
  have h1 := Top.w_a_imem.eq_1 i r
  have h2 := Top.n3196.eq_1 i r
  have h3 := Top.n3320.eq_1 i r
  have h4 := Top.n3197.eq_1 i r
  have h5 := Top.n14147.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `imem_10` after a clock. -/
theorem next_imem_10 (i : In) (r : Regs) : (Top.next i r).imem_10 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 74#7 then i.u_spi_wdata.extractLsb' 0 16 else r.imem_10) := by
  show (Top.n14139 i r) = _
  have h0 := Top.n2673.eq_1 i r
  have h1 := Top.w_a_imem.eq_1 i r
  have h2 := Top.n3216.eq_1 i r
  have h3 := Top.n3320.eq_1 i r
  have h4 := Top.n3217.eq_1 i r
  have h5 := Top.n14139.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `imem_14` after a clock. -/
theorem next_imem_14 (i : In) (r : Regs) : (Top.next i r).imem_14 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 78#7 then i.u_spi_wdata.extractLsb' 0 16 else r.imem_14) := by
  show (Top.n14131 i r) = _
  have h0 := Top.n2673.eq_1 i r
  have h1 := Top.w_a_imem.eq_1 i r
  have h2 := Top.n3236.eq_1 i r
  have h3 := Top.n3320.eq_1 i r
  have h4 := Top.n3237.eq_1 i r
  have h5 := Top.n14131.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `imem_18` after a clock. -/
theorem next_imem_18 (i : In) (r : Regs) : (Top.next i r).imem_18 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 82#7 then i.u_spi_wdata.extractLsb' 0 16 else r.imem_18) := by
  show (Top.n14123 i r) = _
  have h0 := Top.n2673.eq_1 i r
  have h1 := Top.w_a_imem.eq_1 i r
  have h2 := Top.n3256.eq_1 i r
  have h3 := Top.n3320.eq_1 i r
  have h4 := Top.n3257.eq_1 i r
  have h5 := Top.n14123.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `imem_22` after a clock. -/
theorem next_imem_22 (i : In) (r : Regs) : (Top.next i r).imem_22 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 86#7 then i.u_spi_wdata.extractLsb' 0 16 else r.imem_22) := by
  show (Top.n14115 i r) = _
  have h0 := Top.n2673.eq_1 i r
  have h1 := Top.w_a_imem.eq_1 i r
  have h2 := Top.n3276.eq_1 i r
  have h3 := Top.n3320.eq_1 i r
  have h4 := Top.n3277.eq_1 i r
  have h5 := Top.n14115.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `imem_26` after a clock. -/
theorem next_imem_26 (i : In) (r : Regs) : (Top.next i r).imem_26 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 90#7 then i.u_spi_wdata.extractLsb' 0 16 else r.imem_26) := by
  show (Top.n14107 i r) = _
  have h0 := Top.n2673.eq_1 i r
  have h1 := Top.w_a_imem.eq_1 i r
  have h2 := Top.n3296.eq_1 i r
  have h3 := Top.n3320.eq_1 i r
  have h4 := Top.n3297.eq_1 i r
  have h5 := Top.n14107.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `imem_30` after a clock. -/
theorem next_imem_30 (i : In) (r : Regs) : (Top.next i r).imem_30 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 94#7 then i.u_spi_wdata.extractLsb' 0 16 else r.imem_30) := by
  show (Top.n14099 i r) = _
  have h0 := Top.n2673.eq_1 i r
  have h1 := Top.w_a_imem.eq_1 i r
  have h2 := Top.n3316.eq_1 i r
  have h3 := Top.n3320.eq_1 i r
  have h4 := Top.n3317.eq_1 i r
  have h5 := Top.n14099.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `ch_irq_0` after a clock. -/
theorem next_ch_irq_0 (i : In) (r : Regs) : (Top.next i r).ch_irq_0 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 4#7 then i.sm_2_u_sm_irq_o &&& ~~~(i.u_spi_wdata.extractLsb' 0 8) else if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 5#7 then i.sm_2_u_sm_irq_o ||| i.u_spi_wdata.extractLsb' 0 8 else i.sm_2_u_sm_irq_o) := by
  show (Top.n14165 i r) = _
  have h0 := Top.n3069.eq_1 i r
  have h1 := Top.n3070.eq_1 i r
  have h2 := Top.w_a_irq.eq_1 i r
  have h3 := Top.w_a_irqforce.eq_1 i r
  have h4 := Top.n3071.eq_1 i r
  have h5 := Top.n14161.eq_1 i r
  have h6 := Top.n14163.eq_1 i r
  have h7 := Top.n14165.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `in_inv` after a clock. -/
theorem next_in_inv (i : In) (r : Regs) : (Top.next i r).in_inv = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 13#7 then i.u_spi_wdata.extractLsb' 0 20 else r.in_inv) := by
  show (Top.n14169 i r) = _
  have h0 := Top.w_a_ininv.eq_1 i r
  have h1 := Top.n14167.eq_1 i r
  have h2 := Top.n14169.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The input `clkdiv_restart` of state machine 0. -/
theorem o_sm_0_u_sm_clkdiv_restart (i : In) (r : Regs) : Top.out_sm_0_u_sm_clkdiv_restart i r = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 0#7 then i.u_spi_wdata.extractLsb' 8 1 else 0#1) := by
  unfold Top.out_sm_0_u_sm_clkdiv_restart
  have h0 := Top.w_a_ctrl.eq_1 i r
  have h1 := Top.n2681.eq_1 i r
  have h2 := Top.w_clkrestart_v.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The input `host_crc_we` of state machine 0. -/
theorem o_sm_0_u_sm_host_crc_we (i : In) (r : Regs) : Top.out_sm_0_u_sm_host_crc_we i r = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 39#7 then 1#1 else 0#1) := by
  unfold Top.out_sm_0_u_sm_host_crc_we
  have h0 := Top.w_a_sm.eq_1 i r
  have h1 := Top.n3144.eq_1 i r
  have h2 := Top.n146990.eq_1 i r
  have h3 := Top.n3088.eq_1 i r
  have h4 := Top.n3147.eq_1 i r
  have h5 := Top.n3090.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The input `pins_in` of state machine 0. -/
theorem o_sm_0_u_sm_pins_in (i : In) (r : Regs) : Top.out_sm_0_u_sm_pins_in i r = (((0#12 ++ (r.sync2 ^^^ r.in_inv)) &&& 0x000F80FF#32) ||| ((0#12 ++ r.pins_out) &&& 0x00007F00#32)) := by
  unfold Top.out_sm_0_u_sm_pins_in
  have h0 := Top.w_pads_seen.eq_1 i r
  have h1 := Top.n2678.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The input `host_pc_we` of state machine 1. -/
theorem o_sm_1_u_sm_host_pc_we (i : In) (r : Regs) : Top.out_sm_1_u_sm_host_pc_we i r = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 43#7 then 1#1 else 0#1) := by
  unfold Top.out_sm_1_u_sm_host_pc_we
  have h0 := Top.w_a_sm.eq_1 i r
  have h1 := Top.n3144.eq_1 i r
  have h2 := Top.n146980.eq_1 i r
  have h3 := Top.n3117.eq_1 i r
  have h4 := Top.n147520.eq_1 i r
  have h5 := Top.n3114.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The input `rxf_re` of state machine 1. -/
theorem o_sm_1_u_sm_rxf_re (i : In) (r : Regs) : Top.out_sm_1_u_sm_rxf_re i r = (if i.u_spi_rd_strobe = 1#1 ∧ i.u_spi_addr = 21#7 then 1#1 else 0#1) := by
  unfold Top.out_sm_1_u_sm_rxf_re
  have h0 := Top.n167750.eq_1 i r
  have h1 := Top.w_a_rxf.eq_1 i r
  have h2 := Top.n3152.eq_1 i r
  have h3 := Top.n3125.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The input `clkdiv_restart` of state machine 2. -/
theorem o_sm_2_u_sm_clkdiv_restart (i : In) (r : Regs) : Top.out_sm_2_u_sm_clkdiv_restart i r = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 0#7 then i.u_spi_wdata.extractLsb' 10 1 else 0#1) := by
  unfold Top.out_sm_2_u_sm_clkdiv_restart
  have h0 := Top.w_a_ctrl.eq_1 i r
  have h1 := Top.n2681.eq_1 i r
  have h2 := Top.w_clkrestart_v.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The input `host_crc_we` of state machine 2. -/
theorem o_sm_2_u_sm_host_crc_we (i : In) (r : Regs) : Top.out_sm_2_u_sm_host_crc_we i r = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 55#7 then 1#1 else 0#1) := by
  unfold Top.out_sm_2_u_sm_host_crc_we
  have h0 := Top.w_a_sm.eq_1 i r
  have h1 := Top.n3144.eq_1 i r
  have h2 := Top.n146970.eq_1 i r
  have h3 := Top.n3146.eq_1 i r
  have h4 := Top.n3147.eq_1 i r
  have h5 := Top.n3148.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The input `pins_in` of state machine 2. -/
theorem o_sm_2_u_sm_pins_in (i : In) (r : Regs) : Top.out_sm_2_u_sm_pins_in i r = (((0#12 ++ (r.sync2 ^^^ r.in_inv)) &&& 0x000F80FF#32) ||| ((0#12 ++ r.pins_out) &&& 0x00007F00#32)) := by
  unfold Top.out_sm_2_u_sm_pins_in
  have h0 := Top.w_pads_seen.eq_1 i r
  have h1 := Top.n2678.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

end Rtl.TopEq
