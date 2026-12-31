import Rtl.ChipC
import Rtl.Machine
set_option linter.all false
set_option maxRecDepth 10000

/-!
# Matching one clock to one model step

This is the theorem that ties the Verilog of the whole core to the model: `chip_clock`. The chip is
put together here as Yosys sees it, from the top module, the three machines and their six FIFOs,
with a wire for every connection between them (`Wires`, `Wired`). `Holds` says when the chip's
registers hold a state of the model, and `chip_clock` says that after a clock they hold the state
that `ChipState.step` gives. The SPI port is left out here. What it asks for in a clock comes in as
the operation `op`, and `Rtl.ChipI` adds the port itself.
-/

namespace Rtl.Chip
open Corollary
open Rtl.Bridge
open Rtl.Spec (b ofBool)

/-- The registers of the chip: the top module, the three machines (`m0` to `m2`), their TX FIFOs
(`t0` to `t2`) and their RX FIFOs (`x0` to `x2`). The SPI port comes in `Rtl.ChipI`. -/
structure Regs where
  top : Top.Regs
  m0 : Sm.Regs
  m1 : Sm.Regs
  m2 : Sm.Regs
  t0 : Fifo.Regs
  t1 : Fifo.Regs
  t2 : Fifo.Regs
  x0 : Fifo.Regs
  x1 : Fifo.Regs
  x2 : Fifo.Regs

/-- The levels on the wires into every module during one clock. `i0` goes into machine 0, `ft0` into
its TX FIFO, `fr0` into its RX FIFO, and so on. -/
structure Wires where
  top : Top.In
  i0 : Sm.In
  i1 : Sm.In
  i2 : Sm.In
  ft0 : Fifo.In
  ft1 : Fifo.In
  ft2 : Fifo.In
  fr0 : Fifo.In
  fr1 : Fifo.In
  fr2 : Fifo.In

/-- The wires carry what the netlist connects to them: each input of a module is an output of
another one. -/
structure Wired (w : Wires) (c : Regs) : Prop where
  i0 : w.i0 = {
    en := Top.out_sm_0_u_sm_en w.top c.top, restart := Top.out_sm_0_u_sm_restart w.top c.top,
    clkdiv_restart := Top.out_sm_0_u_sm_clkdiv_restart w.top c.top,
    cfg_clkdiv := Top.out_sm_0_u_sm_cfg_clkdiv w.top c.top,
    cfg_execctrl := Top.out_sm_0_u_sm_cfg_execctrl w.top c.top,
    cfg_shiftctrl := Top.out_sm_0_u_sm_cfg_shiftctrl w.top c.top,
    cfg_pinctrl := Top.out_sm_0_u_sm_cfg_pinctrl w.top c.top,
    cfg_crcpoly := Top.out_sm_0_u_sm_cfg_crcpoly w.top c.top,
    imem_data := Top.out_sm_0_u_sm_imem_data w.top c.top, pins_in := Top.out_sm_0_u_sm_pins_in w.top c.top,
    pins_out_i := Top.out_sm_0_u_sm_pins_out_i w.top c.top,
    pins_dir_i := Top.out_sm_0_u_sm_pins_dir_i w.top c.top, irq_i := Top.out_sm_0_u_sm_irq_i w.top c.top,
    host_exec_we := Top.out_sm_0_u_sm_host_exec_we w.top c.top,
    host_exec_data := Top.out_sm_0_u_sm_host_exec_data w.top c.top,
    host_pc_we := Top.out_sm_0_u_sm_host_pc_we w.top c.top,
    host_pc_data := Top.out_sm_0_u_sm_host_pc_data w.top c.top,
    host_crc_we := Top.out_sm_0_u_sm_host_crc_we w.top c.top,
    host_crc_data := Top.out_sm_0_u_sm_host_crc_data w.top c.top, txf_we := Top.out_sm_0_u_sm_txf_we w.top c.top,
    txf_wdata := Top.out_sm_0_u_sm_txf_wdata w.top c.top, rxf_re := Top.out_sm_0_u_sm_rxf_re w.top c.top,
    fdebug_clr := Top.out_sm_0_u_sm_fdebug_clr w.top c.top, u_rx_empty := Fifo.out_empty w.fr0 c.x0,
    u_rx_full := Fifo.out_full w.fr0 c.x0, u_rx_level := Fifo.out_level w.fr0 c.x0,
    u_rx_rdata := Fifo.out_rdata w.fr0 c.x0, u_tx_empty := Fifo.out_empty w.ft0 c.t0,
    u_tx_full := Fifo.out_full w.ft0 c.t0, u_tx_level := Fifo.out_level w.ft0 c.t0,
    u_tx_rdata := Fifo.out_rdata w.ft0 c.t0 }
  ft0 : w.ft0 = { push := Sm0.out_u_tx_push w.i0 c.m0, wdata := Sm0.out_u_tx_wdata w.i0 c.m0, pop := Sm0.out_u_tx_pop w.i0 c.m0 }
  fr0 : w.fr0 = { push := Sm0.out_u_rx_push w.i0 c.m0, wdata := Sm0.out_u_rx_wdata w.i0 c.m0, pop := Sm0.out_u_rx_pop w.i0 c.m0 }
  sm_0_u_sm_crc_o : w.top.sm_0_u_sm_crc_o = Sm0.out_crc_o w.i0 c.m0
  sm_0_u_sm_fdebug : w.top.sm_0_u_sm_fdebug = Sm0.out_fdebug w.i0 c.m0
  sm_0_u_sm_imem_addr : w.top.sm_0_u_sm_imem_addr = Sm0.out_imem_addr w.i0 c.m0
  sm_0_u_sm_instr_o : w.top.sm_0_u_sm_instr_o = Sm0.out_instr_o w.i0 c.m0
  sm_0_u_sm_irq_o : w.top.sm_0_u_sm_irq_o = Sm0.out_irq_o w.i0 c.m0
  sm_0_u_sm_isr_cnt_o : w.top.sm_0_u_sm_isr_cnt_o = Sm0.out_isr_cnt_o w.i0 c.m0
  sm_0_u_sm_osr_cnt_o : w.top.sm_0_u_sm_osr_cnt_o = Sm0.out_osr_cnt_o w.i0 c.m0
  sm_0_u_sm_pc_o : w.top.sm_0_u_sm_pc_o = Sm0.out_pc_o w.i0 c.m0
  sm_0_u_sm_pins_dir_o : w.top.sm_0_u_sm_pins_dir_o = Sm0.out_pins_dir_o w.i0 c.m0
  sm_0_u_sm_pins_out_o : w.top.sm_0_u_sm_pins_out_o = Sm0.out_pins_out_o w.i0 c.m0
  sm_0_u_sm_rx_empty : w.top.sm_0_u_sm_rx_empty = Sm0.out_rx_empty w.i0 c.m0
  sm_0_u_sm_rx_full : w.top.sm_0_u_sm_rx_full = Sm0.out_rx_full w.i0 c.m0
  sm_0_u_sm_rx_level : w.top.sm_0_u_sm_rx_level = Sm0.out_rx_level w.i0 c.m0
  sm_0_u_sm_rxf_rdata : w.top.sm_0_u_sm_rxf_rdata = Sm0.out_rxf_rdata w.i0 c.m0
  sm_0_u_sm_stalled_o : w.top.sm_0_u_sm_stalled_o = Sm0.out_stalled_o w.i0 c.m0
  sm_0_u_sm_tx_empty : w.top.sm_0_u_sm_tx_empty = Sm0.out_tx_empty w.i0 c.m0
  sm_0_u_sm_tx_full : w.top.sm_0_u_sm_tx_full = Sm0.out_tx_full w.i0 c.m0
  sm_0_u_sm_tx_level : w.top.sm_0_u_sm_tx_level = Sm0.out_tx_level w.i0 c.m0
  i1 : w.i1 = {
    en := Top.out_sm_1_u_sm_en w.top c.top, restart := Top.out_sm_1_u_sm_restart w.top c.top,
    clkdiv_restart := Top.out_sm_1_u_sm_clkdiv_restart w.top c.top,
    cfg_clkdiv := Top.out_sm_1_u_sm_cfg_clkdiv w.top c.top,
    cfg_execctrl := Top.out_sm_1_u_sm_cfg_execctrl w.top c.top,
    cfg_shiftctrl := Top.out_sm_1_u_sm_cfg_shiftctrl w.top c.top,
    cfg_pinctrl := Top.out_sm_1_u_sm_cfg_pinctrl w.top c.top,
    cfg_crcpoly := Top.out_sm_1_u_sm_cfg_crcpoly w.top c.top,
    imem_data := Top.out_sm_1_u_sm_imem_data w.top c.top, pins_in := Top.out_sm_1_u_sm_pins_in w.top c.top,
    pins_out_i := Top.out_sm_1_u_sm_pins_out_i w.top c.top,
    pins_dir_i := Top.out_sm_1_u_sm_pins_dir_i w.top c.top, irq_i := Top.out_sm_1_u_sm_irq_i w.top c.top,
    host_exec_we := Top.out_sm_1_u_sm_host_exec_we w.top c.top,
    host_exec_data := Top.out_sm_1_u_sm_host_exec_data w.top c.top,
    host_pc_we := Top.out_sm_1_u_sm_host_pc_we w.top c.top,
    host_pc_data := Top.out_sm_1_u_sm_host_pc_data w.top c.top,
    host_crc_we := Top.out_sm_1_u_sm_host_crc_we w.top c.top,
    host_crc_data := Top.out_sm_1_u_sm_host_crc_data w.top c.top, txf_we := Top.out_sm_1_u_sm_txf_we w.top c.top,
    txf_wdata := Top.out_sm_1_u_sm_txf_wdata w.top c.top, rxf_re := Top.out_sm_1_u_sm_rxf_re w.top c.top,
    fdebug_clr := Top.out_sm_1_u_sm_fdebug_clr w.top c.top, u_rx_empty := Fifo.out_empty w.fr1 c.x1,
    u_rx_full := Fifo.out_full w.fr1 c.x1, u_rx_level := Fifo.out_level w.fr1 c.x1,
    u_rx_rdata := Fifo.out_rdata w.fr1 c.x1, u_tx_empty := Fifo.out_empty w.ft1 c.t1,
    u_tx_full := Fifo.out_full w.ft1 c.t1, u_tx_level := Fifo.out_level w.ft1 c.t1,
    u_tx_rdata := Fifo.out_rdata w.ft1 c.t1 }
  ft1 : w.ft1 = { push := Sm1.out_u_tx_push w.i1 c.m1, wdata := Sm1.out_u_tx_wdata w.i1 c.m1, pop := Sm1.out_u_tx_pop w.i1 c.m1 }
  fr1 : w.fr1 = { push := Sm1.out_u_rx_push w.i1 c.m1, wdata := Sm1.out_u_rx_wdata w.i1 c.m1, pop := Sm1.out_u_rx_pop w.i1 c.m1 }
  sm_1_u_sm_crc_o : w.top.sm_1_u_sm_crc_o = Sm1.out_crc_o w.i1 c.m1
  sm_1_u_sm_fdebug : w.top.sm_1_u_sm_fdebug = Sm1.out_fdebug w.i1 c.m1
  sm_1_u_sm_imem_addr : w.top.sm_1_u_sm_imem_addr = Sm1.out_imem_addr w.i1 c.m1
  sm_1_u_sm_instr_o : w.top.sm_1_u_sm_instr_o = Sm1.out_instr_o w.i1 c.m1
  sm_1_u_sm_irq_o : w.top.sm_1_u_sm_irq_o = Sm1.out_irq_o w.i1 c.m1
  sm_1_u_sm_isr_cnt_o : w.top.sm_1_u_sm_isr_cnt_o = Sm1.out_isr_cnt_o w.i1 c.m1
  sm_1_u_sm_osr_cnt_o : w.top.sm_1_u_sm_osr_cnt_o = Sm1.out_osr_cnt_o w.i1 c.m1
  sm_1_u_sm_pc_o : w.top.sm_1_u_sm_pc_o = Sm1.out_pc_o w.i1 c.m1
  sm_1_u_sm_pins_dir_o : w.top.sm_1_u_sm_pins_dir_o = Sm1.out_pins_dir_o w.i1 c.m1
  sm_1_u_sm_pins_out_o : w.top.sm_1_u_sm_pins_out_o = Sm1.out_pins_out_o w.i1 c.m1
  sm_1_u_sm_rx_empty : w.top.sm_1_u_sm_rx_empty = Sm1.out_rx_empty w.i1 c.m1
  sm_1_u_sm_rx_full : w.top.sm_1_u_sm_rx_full = Sm1.out_rx_full w.i1 c.m1
  sm_1_u_sm_rx_level : w.top.sm_1_u_sm_rx_level = Sm1.out_rx_level w.i1 c.m1
  sm_1_u_sm_rxf_rdata : w.top.sm_1_u_sm_rxf_rdata = Sm1.out_rxf_rdata w.i1 c.m1
  sm_1_u_sm_stalled_o : w.top.sm_1_u_sm_stalled_o = Sm1.out_stalled_o w.i1 c.m1
  sm_1_u_sm_tx_empty : w.top.sm_1_u_sm_tx_empty = Sm1.out_tx_empty w.i1 c.m1
  sm_1_u_sm_tx_full : w.top.sm_1_u_sm_tx_full = Sm1.out_tx_full w.i1 c.m1
  sm_1_u_sm_tx_level : w.top.sm_1_u_sm_tx_level = Sm1.out_tx_level w.i1 c.m1
  i2 : w.i2 = {
    en := Top.out_sm_2_u_sm_en w.top c.top, restart := Top.out_sm_2_u_sm_restart w.top c.top,
    clkdiv_restart := Top.out_sm_2_u_sm_clkdiv_restart w.top c.top,
    cfg_clkdiv := Top.out_sm_2_u_sm_cfg_clkdiv w.top c.top,
    cfg_execctrl := Top.out_sm_2_u_sm_cfg_execctrl w.top c.top,
    cfg_shiftctrl := Top.out_sm_2_u_sm_cfg_shiftctrl w.top c.top,
    cfg_pinctrl := Top.out_sm_2_u_sm_cfg_pinctrl w.top c.top,
    cfg_crcpoly := Top.out_sm_2_u_sm_cfg_crcpoly w.top c.top,
    imem_data := Top.out_sm_2_u_sm_imem_data w.top c.top, pins_in := Top.out_sm_2_u_sm_pins_in w.top c.top,
    pins_out_i := Top.out_sm_2_u_sm_pins_out_i w.top c.top,
    pins_dir_i := Top.out_sm_2_u_sm_pins_dir_i w.top c.top, irq_i := Top.out_sm_2_u_sm_irq_i w.top c.top,
    host_exec_we := Top.out_sm_2_u_sm_host_exec_we w.top c.top,
    host_exec_data := Top.out_sm_2_u_sm_host_exec_data w.top c.top,
    host_pc_we := Top.out_sm_2_u_sm_host_pc_we w.top c.top,
    host_pc_data := Top.out_sm_2_u_sm_host_pc_data w.top c.top,
    host_crc_we := Top.out_sm_2_u_sm_host_crc_we w.top c.top,
    host_crc_data := Top.out_sm_2_u_sm_host_crc_data w.top c.top, txf_we := Top.out_sm_2_u_sm_txf_we w.top c.top,
    txf_wdata := Top.out_sm_2_u_sm_txf_wdata w.top c.top, rxf_re := Top.out_sm_2_u_sm_rxf_re w.top c.top,
    fdebug_clr := Top.out_sm_2_u_sm_fdebug_clr w.top c.top, u_rx_empty := Fifo.out_empty w.fr2 c.x2,
    u_rx_full := Fifo.out_full w.fr2 c.x2, u_rx_level := Fifo.out_level w.fr2 c.x2,
    u_rx_rdata := Fifo.out_rdata w.fr2 c.x2, u_tx_empty := Fifo.out_empty w.ft2 c.t2,
    u_tx_full := Fifo.out_full w.ft2 c.t2, u_tx_level := Fifo.out_level w.ft2 c.t2,
    u_tx_rdata := Fifo.out_rdata w.ft2 c.t2 }
  ft2 : w.ft2 = { push := Sm2.out_u_tx_push w.i2 c.m2, wdata := Sm2.out_u_tx_wdata w.i2 c.m2, pop := Sm2.out_u_tx_pop w.i2 c.m2 }
  fr2 : w.fr2 = { push := Sm2.out_u_rx_push w.i2 c.m2, wdata := Sm2.out_u_rx_wdata w.i2 c.m2, pop := Sm2.out_u_rx_pop w.i2 c.m2 }
  sm_2_u_sm_crc_o : w.top.sm_2_u_sm_crc_o = Sm2.out_crc_o w.i2 c.m2
  sm_2_u_sm_fdebug : w.top.sm_2_u_sm_fdebug = Sm2.out_fdebug w.i2 c.m2
  sm_2_u_sm_imem_addr : w.top.sm_2_u_sm_imem_addr = Sm2.out_imem_addr w.i2 c.m2
  sm_2_u_sm_instr_o : w.top.sm_2_u_sm_instr_o = Sm2.out_instr_o w.i2 c.m2
  sm_2_u_sm_irq_o : w.top.sm_2_u_sm_irq_o = Sm2.out_irq_o w.i2 c.m2
  sm_2_u_sm_isr_cnt_o : w.top.sm_2_u_sm_isr_cnt_o = Sm2.out_isr_cnt_o w.i2 c.m2
  sm_2_u_sm_osr_cnt_o : w.top.sm_2_u_sm_osr_cnt_o = Sm2.out_osr_cnt_o w.i2 c.m2
  sm_2_u_sm_pc_o : w.top.sm_2_u_sm_pc_o = Sm2.out_pc_o w.i2 c.m2
  sm_2_u_sm_pins_dir_o : w.top.sm_2_u_sm_pins_dir_o = Sm2.out_pins_dir_o w.i2 c.m2
  sm_2_u_sm_pins_out_o : w.top.sm_2_u_sm_pins_out_o = Sm2.out_pins_out_o w.i2 c.m2
  sm_2_u_sm_rx_empty : w.top.sm_2_u_sm_rx_empty = Sm2.out_rx_empty w.i2 c.m2
  sm_2_u_sm_rx_full : w.top.sm_2_u_sm_rx_full = Sm2.out_rx_full w.i2 c.m2
  sm_2_u_sm_rx_level : w.top.sm_2_u_sm_rx_level = Sm2.out_rx_level w.i2 c.m2
  sm_2_u_sm_rxf_rdata : w.top.sm_2_u_sm_rxf_rdata = Sm2.out_rxf_rdata w.i2 c.m2
  sm_2_u_sm_stalled_o : w.top.sm_2_u_sm_stalled_o = Sm2.out_stalled_o w.i2 c.m2
  sm_2_u_sm_tx_empty : w.top.sm_2_u_sm_tx_empty = Sm2.out_tx_empty w.i2 c.m2
  sm_2_u_sm_tx_full : w.top.sm_2_u_sm_tx_full = Sm2.out_tx_full w.i2 c.m2
  sm_2_u_sm_tx_level : w.top.sm_2_u_sm_tx_level = Sm2.out_tx_level w.i2 c.m2

/-- The registers of all modules after a clock, from the registers `c` before it and the inputs `w`
of the modules. -/
def nextR (w : Wires) (c : Regs) : Regs :=
  { top := Top.next w.top c.top, m0 := Sm0.next w.i0 c.m0, m1 := Sm1.next w.i1 c.m1, m2 := Sm2.next w.i2 c.m2,
    t0 := Fifo.next w.ft0 c.t0, t1 := Fifo.next w.ft1 c.t1, t2 := Fifo.next w.ft2 c.t2,
    x0 := Fifo.next w.fr0 c.x0, x1 := Fifo.next w.fr1 c.x1, x2 := Fifo.next w.fr2 c.x2 }

/-- The registers after a reset. -/
def resetR : Regs :=
  { top := Top.reset, m0 := Sm0.reset, m1 := Sm1.reset, m2 := Sm2.reset, t0 := Fifo.reset, t1 := Fifo.reset,
    t2 := Fifo.reset, x0 := Fifo.reset, x1 := Fifo.reset, x2 := Fifo.reset }

/-- Inputs for a machine that are all 0. `absM` asks for some and doesn't look at them, so any will
do. -/
def i0 : Sm.In := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The shared registers as the top module has them: 20 pin levels, 8 directions and 8 interrupt
flags. -/
def sharedR (r : Top.Regs) : Shared := ⟨0#12 ++ r.pins_out, 0#24 ++ r.pins_dir, r.ch_irq_0⟩

/-- The model state that the registers hold, with the pins of `sh` and the synchronizer stages `y1`
and `y2`. -/
def absC (c : Regs) (sh : Shared) (y1 y2 : BitVec 20) : ChipState :=
  mk (absM i0 c.m0 (absF c.t0) (absF c.x0)) (absM i0 c.m1 (absF c.t1) (absF c.x1)) (absM i0 c.m2 (absF c.t2) (absF c.x2))
    (cfgR c.top.cfg_clkdiv_0 c.top.cfg_execctrl_0 c.top.cfg_shiftctrl_0 c.top.cfg_pinctrl_0 c.top.cfg_crcpoly_0)
    (cfgR c.top.cfg_clkdiv_1 c.top.cfg_execctrl_1 c.top.cfg_shiftctrl_1 c.top.cfg_pinctrl_1 c.top.cfg_crcpoly_1)
    (cfgR c.top.cfg_clkdiv_2 c.top.cfg_execctrl_2 c.top.cfg_shiftctrl_2 c.top.cfg_pinctrl_2 c.top.cfg_crcpoly_2)
    (imemR c.top) c.top.sm_enable sh ⟨c.top.oe_inv, c.top.out_inv, c.top.in_inv⟩ y1 y2

/-- The pointers of all six FIFOs fit together. -/
def InvC (c : Regs) : Prop := (InvF c.t0 ∧ InvF c.t1 ∧ InvF c.t2) ∧ InvF c.x0 ∧ InvF c.x1 ∧ InvF c.x2

/-- The pads that programs can read: GPIO 0 to 7 and 15 to 19. -/
def readable : BitVec 20 := 0xF80FF#20

/-- **The registers `c` hold the model state `st`.**

Where the two may differ, the difference has no meaning on the chip. There are the registers of pins
that it doesn't have (the model keeps 32 bits, the Verilog 20 levels and 8 directions), and the
synchronizer bits of the output pins, which no program can read. -/
def Holds (c : Regs) (st : ChipState) : Prop :=
  InvC c ∧ ∃ sh y1 y2, Same 0x000FFFFF#32 0x000000FF#32 sh (sharedR c.top) ∧
    y1 &&& readable = c.top.sync1 &&& readable ∧ y2 &&& readable = c.top.sync2 &&& readable ∧ st = absC c sh y1 y2

/-- After a reset the registers hold the state that the model starts in. -/
theorem holds_reset : Holds resetR {} := by
  refine ⟨⟨⟨invF_reset, invF_reset, invF_reset⟩, invF_reset, invF_reset, invF_reset⟩, {}, 0, 0, ⟨rfl, rfl, rfl⟩, rfl, rfl, ?_⟩
  have h : imemR Top.reset = fun _ => 0#16 := by
    funext j; match j with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
    | ⟨4, _⟩ => rfl
    | ⟨5, _⟩ => rfl
    | ⟨6, _⟩ => rfl
    | ⟨7, _⟩ => rfl
    | ⟨8, _⟩ => rfl
    | ⟨9, _⟩ => rfl
    | ⟨10, _⟩ => rfl
    | ⟨11, _⟩ => rfl
    | ⟨12, _⟩ => rfl
    | ⟨13, _⟩ => rfl
    | ⟨14, _⟩ => rfl
    | ⟨15, _⟩ => rfl
    | ⟨16, _⟩ => rfl
    | ⟨17, _⟩ => rfl
    | ⟨18, _⟩ => rfl
    | ⟨19, _⟩ => rfl
    | ⟨20, _⟩ => rfl
    | ⟨21, _⟩ => rfl
    | ⟨22, _⟩ => rfl
    | ⟨23, _⟩ => rfl
    | ⟨24, _⟩ => rfl
    | ⟨25, _⟩ => rfl
    | ⟨26, _⟩ => rfl
    | ⟨27, _⟩ => rfl
    | ⟨28, _⟩ => rfl
    | ⟨29, _⟩ => rfl
    | ⟨30, _⟩ => rfl
    | ⟨31, _⟩ => rfl
    | ⟨n + 32, h⟩ => exact absurd h (by omega)
  have hi : (Array.replicate imemSize 0 : Array (BitVec 16)) = Array.ofFn (fun _ : Fin 32 => 0#16) := by
    decide
  show ({} : ChipState) = mk _ _ _ _ _ _ (imemR Top.reset) _ _ _ _ _
  rw [h]; unfold mk; rw [← hi]; rfl

/-- `pads` are the levels at the chip's input pins in this clock: GPIO 0 to 7 are `uio_in`, 15 to 19
are `ui_in[7:3]`. The bits of the output pins can be anything. -/
def PadsAre (pads : BitVec 20) (t : Top.In) : Prop :=
  pads.extractLsb' 0 8 = t.uio_in ∧ pads.extractLsb' 15 5 = t.ui_in.extractLsb' 3 5

/-- What the programs see of the pins. An input comes from the synchronizer, inverted if the
settings say so. A pin that is only an output reads back its output register. -/
theorem view_eq (c : Regs) (sh : Shared) (y1 y2 : BitVec 20) (h : Same 0x000FFFFF#32 0x000000FF#32 sh (sharedR c.top))
    (hy : y2 &&& readable = c.top.sync2 &&& readable) : (absC c sh y1 y2).pinsView = ((0#12 ++ (c.top.sync2 ^^^ c.top.in_inv)) &&& 0x000F80FF#32) ||| ((0#12 ++ c.top.pins_out) &&& 0x00007F00#32) := by
  have h1 : sh.pinsOut &&& 0x000FFFFF#32 = (0#12 ++ c.top.pins_out) &&& 0x000FFFFF#32 := h.out
  unfold readable at hy
  show ((y2 ^^^ c.top.in_inv).setWidth 32 &&& 0x000F80FF#32) ||| (sh.pinsOut &&& (0x000FFFFF#32 &&& ~~~0x000F80FF#32)) = _
  revert h1 hy
  generalize sh.pinsOut = p; generalize c.top.pins_out = q; generalize c.top.sync2 = y; generalize c.top.in_inv = z
  intro h1 hy
  bv_decide

/-- The program after a clock is the program after the host's operation. -/
theorem imem_eq (op : Option HostOp) (t : Top.In) (r : Top.Regs) (hc : Carries op t) (j : Fin 32) :
    imemR (Top.next t r) j = imemW j op (imemR r j) := by
  have key : ∀ (q : Nat) (x : BitVec 16),
      (if t.u_spi_wr_strobe = 1#1 ∧ t.u_spi_addr = BitVec.ofNat 7 (64 + q) then t.u_spi_wdata.extractLsb' 0 16 else x) =
        imemW q op x := by
    intro q x; rw [reg_eq op t hc _ (fun w => w.extractLsb' 0 16)]; cases op with
    | none => rfl
    | some o => cases o <;> rfl
  match j with
  | ⟨0, _⟩ => exact (TopEq.next_imem_0 t r).trans (key 0 _)
  | ⟨1, _⟩ => exact (TopEq.next_imem_1 t r).trans (key 1 _)
  | ⟨2, _⟩ => exact (TopEq.next_imem_2 t r).trans (key 2 _)
  | ⟨3, _⟩ => exact (TopEq.next_imem_3 t r).trans (key 3 _)
  | ⟨4, _⟩ => exact (TopEq.next_imem_4 t r).trans (key 4 _)
  | ⟨5, _⟩ => exact (TopEq.next_imem_5 t r).trans (key 5 _)
  | ⟨6, _⟩ => exact (TopEq.next_imem_6 t r).trans (key 6 _)
  | ⟨7, _⟩ => exact (TopEq.next_imem_7 t r).trans (key 7 _)
  | ⟨8, _⟩ => exact (TopEq.next_imem_8 t r).trans (key 8 _)
  | ⟨9, _⟩ => exact (TopEq.next_imem_9 t r).trans (key 9 _)
  | ⟨10, _⟩ => exact (TopEq.next_imem_10 t r).trans (key 10 _)
  | ⟨11, _⟩ => exact (TopEq.next_imem_11 t r).trans (key 11 _)
  | ⟨12, _⟩ => exact (TopEq.next_imem_12 t r).trans (key 12 _)
  | ⟨13, _⟩ => exact (TopEq.next_imem_13 t r).trans (key 13 _)
  | ⟨14, _⟩ => exact (TopEq.next_imem_14 t r).trans (key 14 _)
  | ⟨15, _⟩ => exact (TopEq.next_imem_15 t r).trans (key 15 _)
  | ⟨16, _⟩ => exact (TopEq.next_imem_16 t r).trans (key 16 _)
  | ⟨17, _⟩ => exact (TopEq.next_imem_17 t r).trans (key 17 _)
  | ⟨18, _⟩ => exact (TopEq.next_imem_18 t r).trans (key 18 _)
  | ⟨19, _⟩ => exact (TopEq.next_imem_19 t r).trans (key 19 _)
  | ⟨20, _⟩ => exact (TopEq.next_imem_20 t r).trans (key 20 _)
  | ⟨21, _⟩ => exact (TopEq.next_imem_21 t r).trans (key 21 _)
  | ⟨22, _⟩ => exact (TopEq.next_imem_22 t r).trans (key 22 _)
  | ⟨23, _⟩ => exact (TopEq.next_imem_23 t r).trans (key 23 _)
  | ⟨24, _⟩ => exact (TopEq.next_imem_24 t r).trans (key 24 _)
  | ⟨25, _⟩ => exact (TopEq.next_imem_25 t r).trans (key 25 _)
  | ⟨26, _⟩ => exact (TopEq.next_imem_26 t r).trans (key 26 _)
  | ⟨27, _⟩ => exact (TopEq.next_imem_27 t r).trans (key 27 _)
  | ⟨28, _⟩ => exact (TopEq.next_imem_28 t r).trans (key 28 _)
  | ⟨29, _⟩ => exact (TopEq.next_imem_29 t r).trans (key 29 _)
  | ⟨30, _⟩ => exact (TopEq.next_imem_30 t r).trans (key 30 _)
  | ⟨31, _⟩ => exact (TopEq.next_imem_31 t r).trans (key 31 _)
  | ⟨n + 32, h⟩ => exact absurd h (by omega)

/-- What the host's operation does to the interrupt flags, as the netlist has it. -/
theorem irq_eq (op : Option HostOp) (t : Top.In) (hc : Carries op t) (x : BitVec 8) :
    irqW op x = if t.u_spi_wr_strobe = 1#1 ∧ t.u_spi_addr = 4#7 then x &&& ~~~(t.u_spi_wdata.extractLsb' 0 8)
      else if t.u_spi_wr_strobe = 1#1 ∧ t.u_spi_addr = 5#7 then x ||| t.u_spi_wdata.extractLsb' 0 8 else x := by
  rw [reg_eq op t hc 4#7 (fun w => x &&& ~~~(w.extractLsb' 0 8)), reg_eq op t hc 5#7 (fun w => x ||| w.extractLsb' 0 8)]
  cases op with
  | none => rfl
  | some o => cases o <;> rfl

/-- **One clock of the chip is one step of the model.**

`c` are the chip's registers, any values with FIFO pointers that fit together, and `st` is the model
state that they hold. `w` are the levels on its wires during the clock, connected as in the netlist.
`op` is the host operation that the SPI port presents, if there is one, and `pads` are the levels at
the input pins. After the clock the registers hold the model state after `ChipState.step`. -/
theorem chip_clock (c : Regs) (w : Wires) (hw : Wired w c) (st : ChipState) (h : Holds c st) (op : Option HostOp)
    (hop : Carries op w.top) (pads : BitVec 20) (hpad : PadsAre pads w.top) : Holds (nextR w c) (st.step pads op).1 := by
  obtain ⟨⟨⟨ht0, ht1, ht2⟩, hx0, hx1, hx2⟩, sh, y1, y2, hs, hy1, hy2, rfl⟩ := h
  have hv := view_eq c sh y1 y2 hs hy2
  rw [ChipState.step_eq]
  -- machine 0
  have dr0 : Drives (opFor 0 op) w.i0 := drives 0 (by decide) op w.top hop w.i0
    ((congrArg Sm.In.restart hw.i0).trans (TopEq.o_sm_0_u_sm_restart _ _)) ((congrArg Sm.In.clkdiv_restart hw.i0).trans (TopEq.o_sm_0_u_sm_clkdiv_restart _ _))
    ((congrArg Sm.In.host_exec_we hw.i0).trans (TopEq.o_sm_0_u_sm_host_exec_we _ _)) ((congrArg Sm.In.host_pc_we hw.i0).trans (TopEq.o_sm_0_u_sm_host_pc_we _ _))
    ((congrArg Sm.In.host_crc_we hw.i0).trans (TopEq.o_sm_0_u_sm_host_crc_we _ _)) ((congrArg Sm.In.txf_we hw.i0).trans (TopEq.o_sm_0_u_sm_txf_we _ _))
    ((congrArg Sm.In.rxf_re hw.i0).trans (TopEq.o_sm_0_u_sm_rxf_re _ _)) ((congrArg Sm.In.fdebug_clr hw.i0).trans (TopEq.o_sm_0_u_sm_fdebug_clr _ _))
    (congrArg Sm.In.host_exec_data hw.i0) (congrArg Sm.In.host_pc_data hw.i0) (congrArg Sm.In.host_crc_data hw.i0) (congrArg Sm.In.txf_wdata hw.i0)
  have wi0 : w.i0 = wire w.i0 c.t0 c.x0 w.ft0 w.fr0 := by rw [hw.i0]; rfl
  have pi0 : (envC (imemR c.top) (absC c sh y1 y2).pinsView).pinsIn = w.i0.pins_in := by
    rw [(congrArg Sm.In.pins_in hw.i0)]; exact hv.trans (TopEq.o_sm_0_u_sm_pins_in _ _).symm
  have fe0 : (envC (imemR c.top) (absC c sh y1 y2).pinsView).imem c.m0.pc = w.i0.imem_data := by
    rw [(congrArg Sm.In.imem_data hw.i0), TopEq.o_sm_0_u_sm_imem_data, hw.sm_0_u_sm_imem_addr]; exact fetch_eq _ _
  have cf0 : cfgM w.i0 = cfgR c.top.cfg_clkdiv_0 c.top.cfg_execctrl_0 c.top.cfg_shiftctrl_0 c.top.cfg_pinctrl_0 c.top.cfg_crcpoly_0 := by
    rw [cfgM_eq, hw.i0]; rfl
  have en0 : b w.i0.en = c.top.sm_enable.getLsbD 0 := by rw [hw.i0]; exact b_ex c.top.sm_enable 0
  have M0 := machine_clock impl0 w.i0 c.m0 c.t0 c.x0 w.ft0 w.fr0 ht0 hx0 wi0 (opFor 0 op) dr0
    (envC (imemR c.top) (absC c sh y1 y2).pinsView) pi0 fe0
  rw [cf0, en0] at M0
  -- machine 1
  have dr1 : Drives (opFor 1 op) w.i1 := drives 1 (by decide) op w.top hop w.i1
    ((congrArg Sm.In.restart hw.i1).trans (TopEq.o_sm_1_u_sm_restart _ _)) ((congrArg Sm.In.clkdiv_restart hw.i1).trans (TopEq.o_sm_1_u_sm_clkdiv_restart _ _))
    ((congrArg Sm.In.host_exec_we hw.i1).trans (TopEq.o_sm_1_u_sm_host_exec_we _ _)) ((congrArg Sm.In.host_pc_we hw.i1).trans (TopEq.o_sm_1_u_sm_host_pc_we _ _))
    ((congrArg Sm.In.host_crc_we hw.i1).trans (TopEq.o_sm_1_u_sm_host_crc_we _ _)) ((congrArg Sm.In.txf_we hw.i1).trans (TopEq.o_sm_1_u_sm_txf_we _ _))
    ((congrArg Sm.In.rxf_re hw.i1).trans (TopEq.o_sm_1_u_sm_rxf_re _ _)) ((congrArg Sm.In.fdebug_clr hw.i1).trans (TopEq.o_sm_1_u_sm_fdebug_clr _ _))
    (congrArg Sm.In.host_exec_data hw.i1) (congrArg Sm.In.host_pc_data hw.i1) (congrArg Sm.In.host_crc_data hw.i1) (congrArg Sm.In.txf_wdata hw.i1)
  have wi1 : w.i1 = wire w.i1 c.t1 c.x1 w.ft1 w.fr1 := by rw [hw.i1]; rfl
  have pi1 : (envC (imemR c.top) (absC c sh y1 y2).pinsView).pinsIn = w.i1.pins_in := by
    rw [(congrArg Sm.In.pins_in hw.i1)]; exact hv.trans (TopEq.o_sm_1_u_sm_pins_in _ _).symm
  have fe1 : (envC (imemR c.top) (absC c sh y1 y2).pinsView).imem c.m1.pc = w.i1.imem_data := by
    rw [(congrArg Sm.In.imem_data hw.i1), TopEq.o_sm_1_u_sm_imem_data, hw.sm_1_u_sm_imem_addr]; exact fetch_eq _ _
  have cf1 : cfgM w.i1 = cfgR c.top.cfg_clkdiv_1 c.top.cfg_execctrl_1 c.top.cfg_shiftctrl_1 c.top.cfg_pinctrl_1 c.top.cfg_crcpoly_1 := by
    rw [cfgM_eq, hw.i1]; rfl
  have en1 : b w.i1.en = c.top.sm_enable.getLsbD 1 := by rw [hw.i1]; exact b_ex c.top.sm_enable 1
  have M1 := machine_clock impl1 w.i1 c.m1 c.t1 c.x1 w.ft1 w.fr1 ht1 hx1 wi1 (opFor 1 op) dr1
    (envC (imemR c.top) (absC c sh y1 y2).pinsView) pi1 fe1
  rw [cf1, en1] at M1
  -- machine 2
  have dr2 : Drives (opFor 2 op) w.i2 := drives 2 (by decide) op w.top hop w.i2
    ((congrArg Sm.In.restart hw.i2).trans (TopEq.o_sm_2_u_sm_restart _ _)) ((congrArg Sm.In.clkdiv_restart hw.i2).trans (TopEq.o_sm_2_u_sm_clkdiv_restart _ _))
    ((congrArg Sm.In.host_exec_we hw.i2).trans (TopEq.o_sm_2_u_sm_host_exec_we _ _)) ((congrArg Sm.In.host_pc_we hw.i2).trans (TopEq.o_sm_2_u_sm_host_pc_we _ _))
    ((congrArg Sm.In.host_crc_we hw.i2).trans (TopEq.o_sm_2_u_sm_host_crc_we _ _)) ((congrArg Sm.In.txf_we hw.i2).trans (TopEq.o_sm_2_u_sm_txf_we _ _))
    ((congrArg Sm.In.rxf_re hw.i2).trans (TopEq.o_sm_2_u_sm_rxf_re _ _)) ((congrArg Sm.In.fdebug_clr hw.i2).trans (TopEq.o_sm_2_u_sm_fdebug_clr _ _))
    (congrArg Sm.In.host_exec_data hw.i2) (congrArg Sm.In.host_pc_data hw.i2) (congrArg Sm.In.host_crc_data hw.i2) (congrArg Sm.In.txf_wdata hw.i2)
  have wi2 : w.i2 = wire w.i2 c.t2 c.x2 w.ft2 w.fr2 := by rw [hw.i2]; rfl
  have pi2 : (envC (imemR c.top) (absC c sh y1 y2).pinsView).pinsIn = w.i2.pins_in := by
    rw [(congrArg Sm.In.pins_in hw.i2)]; exact hv.trans (TopEq.o_sm_2_u_sm_pins_in _ _).symm
  have fe2 : (envC (imemR c.top) (absC c sh y1 y2).pinsView).imem c.m2.pc = w.i2.imem_data := by
    rw [(congrArg Sm.In.imem_data hw.i2), TopEq.o_sm_2_u_sm_imem_data, hw.sm_2_u_sm_imem_addr]; exact fetch_eq _ _
  have cf2 : cfgM w.i2 = cfgR c.top.cfg_clkdiv_2 c.top.cfg_execctrl_2 c.top.cfg_shiftctrl_2 c.top.cfg_pinctrl_2 c.top.cfg_crcpoly_2 := by
    rw [cfgM_eq, hw.i2]; rfl
  have en2 : b w.i2.en = c.top.sm_enable.getLsbD 2 := by rw [hw.i2]; exact b_ex c.top.sm_enable 2
  have M2 := machine_clock impl2 w.i2 c.m2 c.t2 c.x2 w.ft2 w.fr2 ht2 hx2 wi2 (opFor 2 op) dr2
    (envC (imemR c.top) (absC c sh y1 y2).pinsView) pi2 fe2
  rw [cf2, en2] at M2
  -- the machines read the shared registers of the machine before them
  have sh0 : (⟨w.i0.pins_out_i, w.i0.pins_dir_i, w.i0.irq_i⟩ : Shared) = sharedR c.top := by rw [hw.i0]; rfl
  have sh1 : (⟨w.i1.pins_out_i, w.i1.pins_dir_i, w.i1.irq_i⟩ : Shared) =
      Shared.mk (Sm0.out_pins_out_o w.i0 c.m0) (Sm0.out_pins_dir_o w.i0 c.m0) (Sm0.out_irq_o w.i0 c.m0) := by
    rw [← hw.sm_0_u_sm_pins_out_o, ← hw.sm_0_u_sm_pins_dir_o, ← hw.sm_0_u_sm_irq_o, hw.i1]; rfl
  have sh2 : (⟨w.i2.pins_out_i, w.i2.pins_dir_i, w.i2.irq_i⟩ : Shared) =
      Shared.mk (Sm1.out_pins_out_o w.i1 c.m1) (Sm1.out_pins_dir_o w.i1 c.m1) (Sm1.out_irq_o w.i1 c.m1) := by
    rw [← hw.sm_1_u_sm_pins_out_o, ← hw.sm_1_u_sm_pins_dir_o, ← hw.sm_1_u_sm_irq_o, hw.i2]; rfl
  obtain ⟨n0, m0, a0, o0⟩ := M0
  obtain ⟨n1, m1, a1, o1⟩ := M1
  obtain ⟨n2, m2, a2, o2⟩ := M2
  have q0 : ∀ i, absM i c.m0 (absF c.t0) (absF c.x0) = absM i0 c.m0 (absF c.t0) (absF c.x0) := fun _ => rfl
  have q1 : ∀ i, absM i c.m1 (absF c.t1) (absF c.x1) = absM i0 c.m1 (absF c.t1) (absF c.x1) := fun _ => rfl
  have q2 : ∀ i, absM i c.m2 (absF c.t2) (absF c.x2) = absM i0 c.m2 (absF c.t2) (absF c.x2) := fun _ => rfl
  rw [sh0, q0] at a0 o0; rw [sh1, q1] at a1 o1; rw [sh2, q2] at a2 o2
  try dsimp only at n0 m0 a0 o0 n1 m1 a1 o1 n2 m2 a2 o2
  change InvF (Fifo.next { push := Sm0.out_u_tx_push w.i0 c.m0, wdata := Sm0.out_u_tx_wdata w.i0 c.m0, pop := Sm0.out_u_tx_pop w.i0 c.m0 } c.t0) at n0
  change InvF (Fifo.next { push := Sm0.out_u_rx_push w.i0 c.m0, wdata := Sm0.out_u_rx_wdata w.i0 c.m0, pop := Sm0.out_u_rx_pop w.i0 c.m0 } c.x0) at m0
  change InvF (Fifo.next { push := Sm1.out_u_tx_push w.i1 c.m1, wdata := Sm1.out_u_tx_wdata w.i1 c.m1, pop := Sm1.out_u_tx_pop w.i1 c.m1 } c.t1) at n1
  change InvF (Fifo.next { push := Sm1.out_u_rx_push w.i1 c.m1, wdata := Sm1.out_u_rx_wdata w.i1 c.m1, pop := Sm1.out_u_rx_pop w.i1 c.m1 } c.x1) at m1
  change InvF (Fifo.next { push := Sm2.out_u_tx_push w.i2 c.m2, wdata := Sm2.out_u_tx_wdata w.i2 c.m2, pop := Sm2.out_u_tx_pop w.i2 c.m2 } c.t2) at n2
  change InvF (Fifo.next { push := Sm2.out_u_rx_push w.i2 c.m2, wdata := Sm2.out_u_rx_wdata w.i2 c.m2, pop := Sm2.out_u_rx_pop w.i2 c.m2 } c.x2) at m2
  change absM w.i0 (Sm0.next w.i0 c.m0)
    (absF (Fifo.next { push := Sm0.out_u_tx_push w.i0 c.m0, wdata := Sm0.out_u_tx_wdata w.i0 c.m0, pop := Sm0.out_u_tx_pop w.i0 c.m0 } c.t0))
    (absF (Fifo.next { push := Sm0.out_u_rx_push w.i0 c.m0, wdata := Sm0.out_u_rx_wdata w.i0 c.m0, pop := Sm0.out_u_rx_pop w.i0 c.m0 } c.x0)) = _ at a0
  rw [← hw.ft0] at n0 a0; rw [← hw.fr0] at m0 a0
  change Shared.mk (Sm0.out_pins_out_o w.i0 c.m0) (Sm0.out_pins_dir_o w.i0 c.m0) (Sm0.out_irq_o w.i0 c.m0) = _ at o0
  change absM w.i1 (Sm1.next w.i1 c.m1)
    (absF (Fifo.next { push := Sm1.out_u_tx_push w.i1 c.m1, wdata := Sm1.out_u_tx_wdata w.i1 c.m1, pop := Sm1.out_u_tx_pop w.i1 c.m1 } c.t1))
    (absF (Fifo.next { push := Sm1.out_u_rx_push w.i1 c.m1, wdata := Sm1.out_u_rx_wdata w.i1 c.m1, pop := Sm1.out_u_rx_pop w.i1 c.m1 } c.x1)) = _ at a1
  rw [← hw.ft1] at n1 a1; rw [← hw.fr1] at m1 a1
  change Shared.mk (Sm1.out_pins_out_o w.i1 c.m1) (Sm1.out_pins_dir_o w.i1 c.m1) (Sm1.out_irq_o w.i1 c.m1) = _ at o1
  change absM w.i2 (Sm2.next w.i2 c.m2)
    (absF (Fifo.next { push := Sm2.out_u_tx_push w.i2 c.m2, wdata := Sm2.out_u_tx_wdata w.i2 c.m2, pop := Sm2.out_u_tx_pop w.i2 c.m2 } c.t2))
    (absF (Fifo.next { push := Sm2.out_u_rx_push w.i2 c.m2, wdata := Sm2.out_u_rx_wdata w.i2 c.m2, pop := Sm2.out_u_rx_pop w.i2 c.m2 } c.x2)) = _ at a2
  rw [← hw.ft2] at n2 a2; rw [← hw.fr2] at m2 a2
  change Shared.mk (Sm2.out_pins_out_o w.i2 c.m2) (Sm2.out_pins_dir_o w.i2 c.m2) (Sm2.out_irq_o w.i2 c.m2) = _ at o2
  -- the model's run, machine by machine
  have pre := pre_mk (absM i0 c.m0 (absF c.t0) (absF c.x0)) (absM i0 c.m1 (absF c.t1) (absF c.x1)) (absM i0 c.m2 (absF c.t2) (absF c.x2))
    (cfgR c.top.cfg_clkdiv_0 c.top.cfg_execctrl_0 c.top.cfg_shiftctrl_0 c.top.cfg_pinctrl_0 c.top.cfg_crcpoly_0)
    (cfgR c.top.cfg_clkdiv_1 c.top.cfg_execctrl_1 c.top.cfg_shiftctrl_1 c.top.cfg_pinctrl_1 c.top.cfg_crcpoly_1)
    (cfgR c.top.cfg_clkdiv_2 c.top.cfg_execctrl_2 c.top.cfg_shiftctrl_2 c.top.cfg_pinctrl_2 c.top.cfg_crcpoly_2)
    (imemR c.top) c.top.sm_enable sh ⟨c.top.oe_inv, c.top.out_inv, c.top.in_inv⟩ y1 y2 op
  have pre' : ((absC c sh y1 y2).hostPre op).2 = _ := pre
  try dsimp only
  rw [pre']
  have vw : (mk (preM (opFor 0 op) (absM i0 c.m0 (absF c.t0) (absF c.x0))) (preM (opFor 1 op) (absM i0 c.m1 (absF c.t1) (absF c.x1)))
      (preM (opFor 2 op) (absM i0 c.m2 (absF c.t2) (absF c.x2)))
      (cfgR c.top.cfg_clkdiv_0 c.top.cfg_execctrl_0 c.top.cfg_shiftctrl_0 c.top.cfg_pinctrl_0 c.top.cfg_crcpoly_0)
      (cfgR c.top.cfg_clkdiv_1 c.top.cfg_execctrl_1 c.top.cfg_shiftctrl_1 c.top.cfg_pinctrl_1 c.top.cfg_crcpoly_1)
      (cfgR c.top.cfg_clkdiv_2 c.top.cfg_execctrl_2 c.top.cfg_shiftctrl_2 c.top.cfg_pinctrl_2 c.top.cfg_crcpoly_2)
      (imemR c.top) c.top.sm_enable sh ⟨c.top.oe_inv, c.top.out_inv, c.top.in_inv⟩ y1 y2).pinsView =
      (absC c sh y1 y2).pinsView := rfl
  rw [vw, run_mk]
  generalize envC (imemR c.top) (absC c sh y1 y2).pinsView = E at *
  try dsimp only
  rw [post_mk]
  have s0 := clockM_same (cfgR c.top.cfg_clkdiv_0 c.top.cfg_execctrl_0 c.top.cfg_shiftctrl_0 c.top.cfg_pinctrl_0 c.top.cfg_crcpoly_0) 0 E
    (c.top.sm_enable.getLsbD 0) _ _ (preM (opFor 0 op) (absM i0 c.m0 (absF c.t0) (absF c.x0))) hs
  change _ = (clockM _ 0 E _ _ _).2 at o0
  change _ = (clockM _ 1 E _ _ _).2 at o1
  change _ = (clockM _ 2 E _ _ _).2 at o2
  change _ = postM _ (clockM _ 0 E _ _ _).1 at a0
  change _ = postM _ (clockM _ 1 E _ _ _).1 at a1
  change _ = postM _ (clockM _ 2 E _ _ _).1 at a2
  rw [← o0] at s0
  have s1 := clockM_same (cfgR c.top.cfg_clkdiv_1 c.top.cfg_execctrl_1 c.top.cfg_shiftctrl_1 c.top.cfg_pinctrl_1 c.top.cfg_crcpoly_1) 1 E
    (c.top.sm_enable.getLsbD 1) _ _ (preM (opFor 1 op) (absM i0 c.m1 (absF c.t1) (absF c.x1))) s0.2
  rw [← o1] at s1
  have s2 := clockM_same (cfgR c.top.cfg_clkdiv_2 c.top.cfg_execctrl_2 c.top.cfg_shiftctrl_2 c.top.cfg_pinctrl_2 c.top.cfg_crcpoly_2) 2 E
    (c.top.sm_enable.getLsbD 2) _ _ (preM (opFor 2 op) (absM i0 c.m2 (absF c.t2) (absF c.x2))) s1.2
  rw [← o2] at s2
  rw [s0.1, s1.1, s2.1, ← a0, ← a1, ← a2]
  obtain ⟨p1, p2, p3⟩ := s2.2
  revert p1 p2 p3
  generalize (clockM _ 2 E _ _ _).2 = Z
  intro p1 p2 p3
  try dsimp only at p1 p2 p3
  rw [← hw.sm_2_u_sm_pins_out_o] at p1; rw [← hw.sm_2_u_sm_pins_dir_o] at p2; rw [← hw.sm_2_u_sm_irq_o] at p3
  refine ⟨⟨⟨n0, n1, n2⟩, m0, m1, m2⟩, { Z with irq := irqW op Z.irq }, pads, y1, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · show Z.pinsOut &&& _ = (0#12 ++ (Top.next w.top c.top).pins_out) &&& _
    rw [p1, TopEq.next_pins_out]; generalize w.top.sm_2_u_sm_pins_out_o = x; bv_decide
  · show Z.pinsDir &&& _ = (0#24 ++ (Top.next w.top c.top).pins_dir) &&& _
    rw [p2, TopEq.next_pins_dir]; generalize w.top.sm_2_u_sm_pins_dir_o = x; bv_decide
  · show irqW op Z.irq = (Top.next w.top c.top).ch_irq_0
    rw [p3, TopEq.next_ch_irq_0]
    exact irq_eq op w.top hop _
  · show pads &&& readable = (Top.next w.top c.top).sync1 &&& readable
    rw [TopEq.next_sync1]
    obtain ⟨u1, u2⟩ := hpad
    unfold readable
    revert u1 u2
    generalize c.top.pins_out.extractLsb' 8 7 ^^^ c.top.out_inv.extractLsb' 8 7 = q
    generalize w.top.uio_in = u; generalize w.top.ui_in = v
    intro u1 u2; bv_decide
  · show y1 &&& readable = (Top.next w.top c.top).sync2 &&& readable
    rw [TopEq.next_sync2]; exact hy1
  · have e_en : enW op c.top.sm_enable = (Top.next w.top c.top).sm_enable := by
      rw [TopEq.next_sm_enable, reg_eq op w.top hop _ (fun w => w.extractLsb' 0 4)]
      cases op with | none => rfl | some o => cases o <;> rfl
    have e_g : gpioW op ⟨c.top.oe_inv, c.top.out_inv, c.top.in_inv⟩ =
        ⟨(Top.next w.top c.top).oe_inv, (Top.next w.top c.top).out_inv, (Top.next w.top c.top).in_inv⟩ := by
      rw [TopEq.next_oe_inv, TopEq.next_out_inv, TopEq.next_in_inv, reg_eq op w.top hop _ (fun w => w.extractLsb' 0 8),
        reg_eq op w.top hop _ (fun w => w.extractLsb' 0 15), reg_eq op w.top hop _ (fun w => w.extractLsb' 0 20)]
      cases op with | none => rfl | some o => cases o <;> rfl
    have e_im : (fun j : Fin 32 => imemW j.val op (imemR c.top j)) = imemR (Top.next w.top c.top) :=
      funext fun j => (imem_eq op w.top c.top hop j).symm
    have e_c0 : cfgW 0 op (cfgR c.top.cfg_clkdiv_0 c.top.cfg_execctrl_0 c.top.cfg_shiftctrl_0 c.top.cfg_pinctrl_0 c.top.cfg_crcpoly_0) =
        cfgR (Top.next w.top c.top).cfg_clkdiv_0 (Top.next w.top c.top).cfg_execctrl_0 (Top.next w.top c.top).cfg_shiftctrl_0
          (Top.next w.top c.top).cfg_pinctrl_0 (Top.next w.top c.top).cfg_crcpoly_0 := by
      rw [TopEq.next_cfg_clkdiv_0, TopEq.next_cfg_execctrl_0, TopEq.next_cfg_shiftctrl_0, TopEq.next_cfg_pinctrl_0, TopEq.next_cfg_crcpoly_0]
      exact (cfg_eq 0 op w.top hop _ _ _ _ _).symm
    have e_c1 : cfgW 1 op (cfgR c.top.cfg_clkdiv_1 c.top.cfg_execctrl_1 c.top.cfg_shiftctrl_1 c.top.cfg_pinctrl_1 c.top.cfg_crcpoly_1) =
        cfgR (Top.next w.top c.top).cfg_clkdiv_1 (Top.next w.top c.top).cfg_execctrl_1 (Top.next w.top c.top).cfg_shiftctrl_1
          (Top.next w.top c.top).cfg_pinctrl_1 (Top.next w.top c.top).cfg_crcpoly_1 := by
      rw [TopEq.next_cfg_clkdiv_1, TopEq.next_cfg_execctrl_1, TopEq.next_cfg_shiftctrl_1, TopEq.next_cfg_pinctrl_1, TopEq.next_cfg_crcpoly_1]
      exact (cfg_eq 1 op w.top hop _ _ _ _ _).symm
    have e_c2 : cfgW 2 op (cfgR c.top.cfg_clkdiv_2 c.top.cfg_execctrl_2 c.top.cfg_shiftctrl_2 c.top.cfg_pinctrl_2 c.top.cfg_crcpoly_2) =
        cfgR (Top.next w.top c.top).cfg_clkdiv_2 (Top.next w.top c.top).cfg_execctrl_2 (Top.next w.top c.top).cfg_shiftctrl_2
          (Top.next w.top c.top).cfg_pinctrl_2 (Top.next w.top c.top).cfg_crcpoly_2 := by
      rw [TopEq.next_cfg_clkdiv_2, TopEq.next_cfg_execctrl_2, TopEq.next_cfg_shiftctrl_2, TopEq.next_cfg_pinctrl_2, TopEq.next_cfg_crcpoly_2]
      exact (cfg_eq 2 op w.top hop _ _ _ _ _).symm
    rw [e_en, e_g, e_im, e_c0, e_c1, e_c2]
    rfl

end Rtl.Chip
