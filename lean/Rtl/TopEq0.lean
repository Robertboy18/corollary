import Std.Tactic.BVDecide
import Rtl.Top
set_option linter.all false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-!
# What the top module does, register by register (1 of 4)

`Rtl.Top` is the netlist of the top module, which has the program memory, the settings and the pins,
and wires the SPI port and the three state machines together. A theorem `next_x` says in readable
words what the register `x` holds after a clock, and a theorem `o_x` what the output `x` is. The
inputs of the state machines are outputs here, too. The theorems are spread over 4 files, so that
Lean can check them in parallel. `Rtl/ChipC.lean` and the files after it put them together.

Written by `tools/rtl/mktop.py`.
-/

namespace Rtl.TopEq
open Rtl.Top (In Regs)

/-- The register `cfg_clkdiv_0` after a clock. -/
theorem next_cfg_clkdiv_0 (i : In) (r : Regs) : (Top.next i r).cfg_clkdiv_0 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 32#7 then i.u_spi_wdata.extractLsb' 0 16 else r.cfg_clkdiv_0) := by
  show (Top.n14095 i r) = _
  have h0 := Top.w_a_sm.eq_1 i r
  have h1 := Top.n146990.eq_1 i r
  have h2 := Top.n148090.eq_1 i r
  have h3 := Top.n3343.eq_1 i r
  have h4 := Top.w_a_sm_built.eq_1 i r
  have h5 := Top.n3344.eq_1 i r
  have h6 := Top.n3328.eq_1 i r
  have h7 := Top.n14093.eq_1 i r
  have h8 := Top.n14095.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `cfg_crcpoly_0` after a clock. -/
theorem next_cfg_crcpoly_0 (i : In) (r : Regs) : (Top.next i r).cfg_crcpoly_0 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 38#7 then i.u_spi_wdata else r.cfg_crcpoly_0) := by
  show (Top.n14069 i r) = _
  have h0 := Top.w_a_sm.eq_1 i r
  have h1 := Top.n146990.eq_1 i r
  have h2 := Top.n147490.eq_1 i r
  have h3 := Top.n3343.eq_1 i r
  have h4 := Top.w_a_sm_built.eq_1 i r
  have h5 := Top.n3344.eq_1 i r
  have h6 := Top.n3328.eq_1 i r
  have h7 := Top.n14067.eq_1 i r
  have h8 := Top.n14069.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `cfg_pinctrl_1` after a clock. -/
theorem next_cfg_pinctrl_1 (i : In) (r : Regs) : (Top.next i r).cfg_pinctrl_1 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 45#7 then i.u_spi_wdata else r.cfg_pinctrl_1) := by
  show (Top.n14044 i r) = _
  have h0 := Top.w_a_sm.eq_1 i r
  have h1 := Top.n146980.eq_1 i r
  have h2 := Top.n147500.eq_1 i r
  have h3 := Top.n3343.eq_1 i r
  have h4 := Top.w_a_sm_built.eq_1 i r
  have h5 := Top.n3344.eq_1 i r
  have h6 := Top.n3334.eq_1 i r
  have h7 := Top.n14042.eq_1 i r
  have h8 := Top.n14044.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `cfg_shiftctrl_2` after a clock. -/
theorem next_cfg_shiftctrl_2 (i : In) (r : Regs) : (Top.next i r).cfg_shiftctrl_2 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 50#7 then i.u_spi_wdata.extractLsb' 0 17 else r.cfg_shiftctrl_2) := by
  show (Top.n14020 i r) = _
  have h0 := Top.w_a_sm.eq_1 i r
  have h1 := Top.n146970.eq_1 i r
  have h2 := Top.n147530.eq_1 i r
  have h3 := Top.n3343.eq_1 i r
  have h4 := Top.w_a_sm_built.eq_1 i r
  have h5 := Top.n3344.eq_1 i r
  have h6 := Top.n3340.eq_1 i r
  have h7 := Top.n14018.eq_1 i r
  have h8 := Top.n14020.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `cfg_execctrl_3` after a clock. -/
theorem next_cfg_execctrl_3 (i : In) (r : Regs) : (Top.next i r).cfg_execctrl_3 = (r.cfg_execctrl_3) := by
  show (Top.n13997 i r) = _
  have h0 := Top.w_a_sm.eq_1 i r
  have h1 := Top.n157280.eq_1 i r
  have h2 := Top.n3343.eq_1 i r
  have h3 := Top.w_a_sm_built.eq_1 i r
  have h4 := Top.n3344.eq_1 i r
  have h5 := Top.n146960.eq_1 i r
  have h6 := Top.n3346.eq_1 i r
  have h7 := Top.n13995.eq_1 i r
  have h8 := Top.n13997.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `imem_0` after a clock. -/
theorem next_imem_0 (i : In) (r : Regs) : (Top.next i r).imem_0 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 64#7 then i.u_spi_wdata.extractLsb' 0 16 else r.imem_0) := by
  show (Top.n14159 i r) = _
  have h0 := Top.n2673.eq_1 i r
  have h1 := Top.w_a_imem.eq_1 i r
  have h2 := Top.n3166.eq_1 i r
  have h3 := Top.n3320.eq_1 i r
  have h4 := Top.n3167.eq_1 i r
  have h5 := Top.n14159.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `imem_4` after a clock. -/
theorem next_imem_4 (i : In) (r : Regs) : (Top.next i r).imem_4 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 68#7 then i.u_spi_wdata.extractLsb' 0 16 else r.imem_4) := by
  show (Top.n14151 i r) = _
  have h0 := Top.n2673.eq_1 i r
  have h1 := Top.w_a_imem.eq_1 i r
  have h2 := Top.n3186.eq_1 i r
  have h3 := Top.n3320.eq_1 i r
  have h4 := Top.n3187.eq_1 i r
  have h5 := Top.n14151.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `imem_8` after a clock. -/
theorem next_imem_8 (i : In) (r : Regs) : (Top.next i r).imem_8 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 72#7 then i.u_spi_wdata.extractLsb' 0 16 else r.imem_8) := by
  show (Top.n14143 i r) = _
  have h0 := Top.n2673.eq_1 i r
  have h1 := Top.w_a_imem.eq_1 i r
  have h2 := Top.n3206.eq_1 i r
  have h3 := Top.n3320.eq_1 i r
  have h4 := Top.n3207.eq_1 i r
  have h5 := Top.n14143.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `imem_12` after a clock. -/
theorem next_imem_12 (i : In) (r : Regs) : (Top.next i r).imem_12 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 76#7 then i.u_spi_wdata.extractLsb' 0 16 else r.imem_12) := by
  show (Top.n14135 i r) = _
  have h0 := Top.n2673.eq_1 i r
  have h1 := Top.w_a_imem.eq_1 i r
  have h2 := Top.n3226.eq_1 i r
  have h3 := Top.n3320.eq_1 i r
  have h4 := Top.n3227.eq_1 i r
  have h5 := Top.n14135.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `imem_16` after a clock. -/
theorem next_imem_16 (i : In) (r : Regs) : (Top.next i r).imem_16 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 80#7 then i.u_spi_wdata.extractLsb' 0 16 else r.imem_16) := by
  show (Top.n14127 i r) = _
  have h0 := Top.n2673.eq_1 i r
  have h1 := Top.w_a_imem.eq_1 i r
  have h2 := Top.n3246.eq_1 i r
  have h3 := Top.n3320.eq_1 i r
  have h4 := Top.n3247.eq_1 i r
  have h5 := Top.n14127.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `imem_20` after a clock. -/
theorem next_imem_20 (i : In) (r : Regs) : (Top.next i r).imem_20 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 84#7 then i.u_spi_wdata.extractLsb' 0 16 else r.imem_20) := by
  show (Top.n14119 i r) = _
  have h0 := Top.n2673.eq_1 i r
  have h1 := Top.w_a_imem.eq_1 i r
  have h2 := Top.n3266.eq_1 i r
  have h3 := Top.n3320.eq_1 i r
  have h4 := Top.n3267.eq_1 i r
  have h5 := Top.n14119.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `imem_24` after a clock. -/
theorem next_imem_24 (i : In) (r : Regs) : (Top.next i r).imem_24 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 88#7 then i.u_spi_wdata.extractLsb' 0 16 else r.imem_24) := by
  show (Top.n14111 i r) = _
  have h0 := Top.n2673.eq_1 i r
  have h1 := Top.w_a_imem.eq_1 i r
  have h2 := Top.n3286.eq_1 i r
  have h3 := Top.n3320.eq_1 i r
  have h4 := Top.n3287.eq_1 i r
  have h5 := Top.n14111.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `imem_28` after a clock. -/
theorem next_imem_28 (i : In) (r : Regs) : (Top.next i r).imem_28 = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 92#7 then i.u_spi_wdata.extractLsb' 0 16 else r.imem_28) := by
  show (Top.n14103 i r) = _
  have h0 := Top.n2673.eq_1 i r
  have h1 := Top.w_a_imem.eq_1 i r
  have h2 := Top.n3306.eq_1 i r
  have h3 := Top.n3320.eq_1 i r
  have h4 := Top.n3307.eq_1 i r
  have h5 := Top.n14103.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `pins_out` after a clock. -/
theorem next_pins_out (i : In) (r : Regs) : (Top.next i r).pins_out = (i.sm_2_u_sm_pins_out_o.extractLsb' 0 20) := by
  show (i.sm_2_u_sm_pins_out_o.extractLsb' 0 20) = _
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `oe_inv` after a clock. -/
theorem next_oe_inv (i : In) (r : Regs) : (Top.next i r).oe_inv = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 9#7 then i.u_spi_wdata.extractLsb' 0 8 else r.oe_inv) := by
  show (Top.n14177 i r) = _
  have h0 := Top.w_a_oeinv.eq_1 i r
  have h1 := Top.n14175.eq_1 i r
  have h2 := Top.n14177.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The register `sync1` after a clock. -/
theorem next_sync1 (i : In) (r : Regs) : (Top.next i r).sync1 = (i.ui_in.extractLsb' 3 5 ++ (r.pins_out.extractLsb' 8 7 ^^^ r.out_inv.extractLsb' 8 7) ++ i.uio_in) := by
  show ((i.ui_in.extractLsb' 3 5) ++ (Top.n3074 i r) ++ i.uio_in) = _
  have h0 := Top.n3074.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The input `host_pc_we` of state machine 0. -/
theorem o_sm_0_u_sm_host_pc_we (i : In) (r : Regs) : Top.out_sm_0_u_sm_host_pc_we i r = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 35#7 then 1#1 else 0#1) := by
  unfold Top.out_sm_0_u_sm_host_pc_we
  have h0 := Top.w_a_sm.eq_1 i r
  have h1 := Top.n3144.eq_1 i r
  have h2 := Top.n146990.eq_1 i r
  have h3 := Top.n3088.eq_1 i r
  have h4 := Top.n147520.eq_1 i r
  have h5 := Top.n3085.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The input `rxf_re` of state machine 0. -/
theorem o_sm_0_u_sm_rxf_re (i : In) (r : Regs) : Top.out_sm_0_u_sm_rxf_re i r = (if i.u_spi_rd_strobe = 1#1 ∧ i.u_spi_addr = 20#7 then 1#1 else 0#1) := by
  unfold Top.out_sm_0_u_sm_rxf_re
  have h0 := Top.n167760.eq_1 i r
  have h1 := Top.w_a_rxf.eq_1 i r
  have h2 := Top.n3152.eq_1 i r
  have h3 := Top.n3096.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The input `clkdiv_restart` of state machine 1. -/
theorem o_sm_1_u_sm_clkdiv_restart (i : In) (r : Regs) : Top.out_sm_1_u_sm_clkdiv_restart i r = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 0#7 then i.u_spi_wdata.extractLsb' 9 1 else 0#1) := by
  unfold Top.out_sm_1_u_sm_clkdiv_restart
  have h0 := Top.w_a_ctrl.eq_1 i r
  have h1 := Top.n2681.eq_1 i r
  have h2 := Top.w_clkrestart_v.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The input `host_crc_we` of state machine 1. -/
theorem o_sm_1_u_sm_host_crc_we (i : In) (r : Regs) : Top.out_sm_1_u_sm_host_crc_we i r = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 47#7 then 1#1 else 0#1) := by
  unfold Top.out_sm_1_u_sm_host_crc_we
  have h0 := Top.w_a_sm.eq_1 i r
  have h1 := Top.n3144.eq_1 i r
  have h2 := Top.n146980.eq_1 i r
  have h3 := Top.n3117.eq_1 i r
  have h4 := Top.n3147.eq_1 i r
  have h5 := Top.n3119.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The input `pins_in` of state machine 1. -/
theorem o_sm_1_u_sm_pins_in (i : In) (r : Regs) : Top.out_sm_1_u_sm_pins_in i r = (((0#12 ++ (r.sync2 ^^^ r.in_inv)) &&& 0x000F80FF#32) ||| ((0#12 ++ r.pins_out) &&& 0x00007F00#32)) := by
  unfold Top.out_sm_1_u_sm_pins_in
  have h0 := Top.w_pads_seen.eq_1 i r
  have h1 := Top.n2678.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The input `host_pc_we` of state machine 2. -/
theorem o_sm_2_u_sm_host_pc_we (i : In) (r : Regs) : Top.out_sm_2_u_sm_host_pc_we i r = (if i.u_spi_wr_strobe = 1#1 ∧ i.u_spi_addr = 51#7 then 1#1 else 0#1) := by
  unfold Top.out_sm_2_u_sm_host_pc_we
  have h0 := Top.w_a_sm.eq_1 i r
  have h1 := Top.n3144.eq_1 i r
  have h2 := Top.n146970.eq_1 i r
  have h3 := Top.n3146.eq_1 i r
  have h4 := Top.n147520.eq_1 i r
  have h5 := Top.n3143.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The input `rxf_re` of state machine 2. -/
theorem o_sm_2_u_sm_rxf_re (i : In) (r : Regs) : Top.out_sm_2_u_sm_rxf_re i r = (if i.u_spi_rd_strobe = 1#1 ∧ i.u_spi_addr = 22#7 then 1#1 else 0#1) := by
  unfold Top.out_sm_2_u_sm_rxf_re
  have h0 := Top.n167740.eq_1 i r
  have h1 := Top.w_a_rxf.eq_1 i r
  have h2 := Top.n3152.eq_1 i r
  have h3 := Top.n3154.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

/-- The output `uio_oe`. -/
theorem o_uio_oe (i : In) (r : Regs) : Top.out_uio_oe i r = (r.pins_dir ^^^ r.oe_inv) := by
  unfold Top.out_uio_oe
  have h0 := Top.w_uio_oe.eq_1 i r
  first | rfl | bv_decide (config := { timeout := 300 })

end Rtl.TopEq
