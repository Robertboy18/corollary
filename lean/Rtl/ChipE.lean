import Rtl.ChipD
set_option linter.all false
set_option maxRecDepth 10000

/-!
# Running the chip model

`Rtl.ChipD` speaks of wires that fit together. Here we show that there are always such wires,
because no module waits for itself within a clock (`wired_wires`). That makes one clock of the chip
a function of its registers and its inputs, `stepR`. Then come whole runs, in a loop with whatever
is connected to the pins: the environment sees the chip's output pins and sets its input pins.
`run_eq` says that on every clock of such a run the chip shows the output pins of the model, in any
of the environments of `Corollary.Scenario`.
-/

namespace Rtl.Chip
open Corollary
open Rtl.Bridge

/-- What enters the core in one clock: the pins, and what the SPI port holds in its registers. -/
structure Ext where
  ui_in : BitVec 8
  uio_in : BitVec 8
  ena : BitVec 1
  addr : BitVec 7
  miso : BitVec 1
  rd : BitVec 1
  wdata : BitVec 32
  wr : BitVec 1

/-- The inputs of the top module, if the machines have the inputs `a0`, `a1` and `a2`. -/
def topIn (e : Ext) (c : Regs) (a0 a1 a2 : Sm.In) : Top.In := {
    ui_in := e.ui_in,
    uio_in := e.uio_in,
    ena := e.ena,
    sm_0_u_sm_crc_o := Sm0.out_crc_o a0 c.m0,
    sm_0_u_sm_fdebug := Sm0.out_fdebug a0 c.m0,
    sm_0_u_sm_imem_addr := Sm0.out_imem_addr a0 c.m0,
    sm_0_u_sm_instr_o := Sm0.out_instr_o a0 c.m0,
    sm_0_u_sm_irq_o := Sm0.out_irq_o a0 c.m0,
    sm_0_u_sm_isr_cnt_o := Sm0.out_isr_cnt_o a0 c.m0,
    sm_0_u_sm_osr_cnt_o := Sm0.out_osr_cnt_o a0 c.m0,
    sm_0_u_sm_pc_o := Sm0.out_pc_o a0 c.m0,
    sm_0_u_sm_pins_dir_o := Sm0.out_pins_dir_o a0 c.m0,
    sm_0_u_sm_pins_out_o := Sm0.out_pins_out_o a0 c.m0,
    sm_0_u_sm_rx_empty := Sm0.out_rx_empty a0 c.m0,
    sm_0_u_sm_rx_full := Sm0.out_rx_full a0 c.m0,
    sm_0_u_sm_rx_level := Sm0.out_rx_level a0 c.m0,
    sm_0_u_sm_rxf_rdata := Sm0.out_rxf_rdata a0 c.m0,
    sm_0_u_sm_stalled_o := Sm0.out_stalled_o a0 c.m0,
    sm_0_u_sm_tx_empty := Sm0.out_tx_empty a0 c.m0,
    sm_0_u_sm_tx_full := Sm0.out_tx_full a0 c.m0,
    sm_0_u_sm_tx_level := Sm0.out_tx_level a0 c.m0,
    sm_1_u_sm_crc_o := Sm1.out_crc_o a1 c.m1,
    sm_1_u_sm_fdebug := Sm1.out_fdebug a1 c.m1,
    sm_1_u_sm_imem_addr := Sm1.out_imem_addr a1 c.m1,
    sm_1_u_sm_instr_o := Sm1.out_instr_o a1 c.m1,
    sm_1_u_sm_irq_o := Sm1.out_irq_o a1 c.m1,
    sm_1_u_sm_isr_cnt_o := Sm1.out_isr_cnt_o a1 c.m1,
    sm_1_u_sm_osr_cnt_o := Sm1.out_osr_cnt_o a1 c.m1,
    sm_1_u_sm_pc_o := Sm1.out_pc_o a1 c.m1,
    sm_1_u_sm_pins_dir_o := Sm1.out_pins_dir_o a1 c.m1,
    sm_1_u_sm_pins_out_o := Sm1.out_pins_out_o a1 c.m1,
    sm_1_u_sm_rx_empty := Sm1.out_rx_empty a1 c.m1,
    sm_1_u_sm_rx_full := Sm1.out_rx_full a1 c.m1,
    sm_1_u_sm_rx_level := Sm1.out_rx_level a1 c.m1,
    sm_1_u_sm_rxf_rdata := Sm1.out_rxf_rdata a1 c.m1,
    sm_1_u_sm_stalled_o := Sm1.out_stalled_o a1 c.m1,
    sm_1_u_sm_tx_empty := Sm1.out_tx_empty a1 c.m1,
    sm_1_u_sm_tx_full := Sm1.out_tx_full a1 c.m1,
    sm_1_u_sm_tx_level := Sm1.out_tx_level a1 c.m1,
    sm_2_u_sm_crc_o := Sm2.out_crc_o a2 c.m2,
    sm_2_u_sm_fdebug := Sm2.out_fdebug a2 c.m2,
    sm_2_u_sm_imem_addr := Sm2.out_imem_addr a2 c.m2,
    sm_2_u_sm_instr_o := Sm2.out_instr_o a2 c.m2,
    sm_2_u_sm_irq_o := Sm2.out_irq_o a2 c.m2,
    sm_2_u_sm_isr_cnt_o := Sm2.out_isr_cnt_o a2 c.m2,
    sm_2_u_sm_osr_cnt_o := Sm2.out_osr_cnt_o a2 c.m2,
    sm_2_u_sm_pc_o := Sm2.out_pc_o a2 c.m2,
    sm_2_u_sm_pins_dir_o := Sm2.out_pins_dir_o a2 c.m2,
    sm_2_u_sm_pins_out_o := Sm2.out_pins_out_o a2 c.m2,
    sm_2_u_sm_rx_empty := Sm2.out_rx_empty a2 c.m2,
    sm_2_u_sm_rx_full := Sm2.out_rx_full a2 c.m2,
    sm_2_u_sm_rx_level := Sm2.out_rx_level a2 c.m2,
    sm_2_u_sm_rxf_rdata := Sm2.out_rxf_rdata a2 c.m2,
    sm_2_u_sm_stalled_o := Sm2.out_stalled_o a2 c.m2,
    sm_2_u_sm_tx_empty := Sm2.out_tx_empty a2 c.m2,
    sm_2_u_sm_tx_full := Sm2.out_tx_full a2 c.m2,
    sm_2_u_sm_tx_level := Sm2.out_tx_level a2 c.m2,
    u_spi_addr := e.addr,
    u_spi_miso := e.miso,
    u_spi_rd_strobe := e.rd,
    u_spi_wdata := e.wdata,
    u_spi_wr_strobe := e.wr }

/-- The inputs of machine 0, from the top module and its two FIFOs. -/
def smIn0 (t : Top.In) (z : Fifo.In) (c : Regs) : Sm.In := {
    en := Top.out_sm_0_u_sm_en t c.top,
    restart := Top.out_sm_0_u_sm_restart t c.top,
    clkdiv_restart := Top.out_sm_0_u_sm_clkdiv_restart t c.top,
    cfg_clkdiv := Top.out_sm_0_u_sm_cfg_clkdiv t c.top,
    cfg_execctrl := Top.out_sm_0_u_sm_cfg_execctrl t c.top,
    cfg_shiftctrl := Top.out_sm_0_u_sm_cfg_shiftctrl t c.top,
    cfg_pinctrl := Top.out_sm_0_u_sm_cfg_pinctrl t c.top,
    cfg_crcpoly := Top.out_sm_0_u_sm_cfg_crcpoly t c.top,
    imem_data := Top.out_sm_0_u_sm_imem_data t c.top,
    pins_in := Top.out_sm_0_u_sm_pins_in t c.top,
    pins_out_i := Top.out_sm_0_u_sm_pins_out_i t c.top,
    pins_dir_i := Top.out_sm_0_u_sm_pins_dir_i t c.top,
    irq_i := Top.out_sm_0_u_sm_irq_i t c.top,
    host_exec_we := Top.out_sm_0_u_sm_host_exec_we t c.top,
    host_exec_data := Top.out_sm_0_u_sm_host_exec_data t c.top,
    host_pc_we := Top.out_sm_0_u_sm_host_pc_we t c.top,
    host_pc_data := Top.out_sm_0_u_sm_host_pc_data t c.top,
    host_crc_we := Top.out_sm_0_u_sm_host_crc_we t c.top,
    host_crc_data := Top.out_sm_0_u_sm_host_crc_data t c.top,
    txf_we := Top.out_sm_0_u_sm_txf_we t c.top,
    txf_wdata := Top.out_sm_0_u_sm_txf_wdata t c.top,
    rxf_re := Top.out_sm_0_u_sm_rxf_re t c.top,
    fdebug_clr := Top.out_sm_0_u_sm_fdebug_clr t c.top,
    u_rx_empty := Fifo.out_empty z c.x0,
    u_rx_full := Fifo.out_full z c.x0,
    u_rx_level := Fifo.out_level z c.x0,
    u_rx_rdata := Fifo.out_rdata z c.x0,
    u_tx_empty := Fifo.out_empty z c.t0,
    u_tx_full := Fifo.out_full z c.t0,
    u_tx_level := Fifo.out_level z c.t0,
    u_tx_rdata := Fifo.out_rdata z c.t0 }

/-- The inputs of machine 1, from the top module and its two FIFOs. -/
def smIn1 (t : Top.In) (z : Fifo.In) (c : Regs) : Sm.In := {
    en := Top.out_sm_1_u_sm_en t c.top,
    restart := Top.out_sm_1_u_sm_restart t c.top,
    clkdiv_restart := Top.out_sm_1_u_sm_clkdiv_restart t c.top,
    cfg_clkdiv := Top.out_sm_1_u_sm_cfg_clkdiv t c.top,
    cfg_execctrl := Top.out_sm_1_u_sm_cfg_execctrl t c.top,
    cfg_shiftctrl := Top.out_sm_1_u_sm_cfg_shiftctrl t c.top,
    cfg_pinctrl := Top.out_sm_1_u_sm_cfg_pinctrl t c.top,
    cfg_crcpoly := Top.out_sm_1_u_sm_cfg_crcpoly t c.top,
    imem_data := Top.out_sm_1_u_sm_imem_data t c.top,
    pins_in := Top.out_sm_1_u_sm_pins_in t c.top,
    pins_out_i := Top.out_sm_1_u_sm_pins_out_i t c.top,
    pins_dir_i := Top.out_sm_1_u_sm_pins_dir_i t c.top,
    irq_i := Top.out_sm_1_u_sm_irq_i t c.top,
    host_exec_we := Top.out_sm_1_u_sm_host_exec_we t c.top,
    host_exec_data := Top.out_sm_1_u_sm_host_exec_data t c.top,
    host_pc_we := Top.out_sm_1_u_sm_host_pc_we t c.top,
    host_pc_data := Top.out_sm_1_u_sm_host_pc_data t c.top,
    host_crc_we := Top.out_sm_1_u_sm_host_crc_we t c.top,
    host_crc_data := Top.out_sm_1_u_sm_host_crc_data t c.top,
    txf_we := Top.out_sm_1_u_sm_txf_we t c.top,
    txf_wdata := Top.out_sm_1_u_sm_txf_wdata t c.top,
    rxf_re := Top.out_sm_1_u_sm_rxf_re t c.top,
    fdebug_clr := Top.out_sm_1_u_sm_fdebug_clr t c.top,
    u_rx_empty := Fifo.out_empty z c.x1,
    u_rx_full := Fifo.out_full z c.x1,
    u_rx_level := Fifo.out_level z c.x1,
    u_rx_rdata := Fifo.out_rdata z c.x1,
    u_tx_empty := Fifo.out_empty z c.t1,
    u_tx_full := Fifo.out_full z c.t1,
    u_tx_level := Fifo.out_level z c.t1,
    u_tx_rdata := Fifo.out_rdata z c.t1 }

/-- The inputs of machine 2, from the top module and its two FIFOs. -/
def smIn2 (t : Top.In) (z : Fifo.In) (c : Regs) : Sm.In := {
    en := Top.out_sm_2_u_sm_en t c.top,
    restart := Top.out_sm_2_u_sm_restart t c.top,
    clkdiv_restart := Top.out_sm_2_u_sm_clkdiv_restart t c.top,
    cfg_clkdiv := Top.out_sm_2_u_sm_cfg_clkdiv t c.top,
    cfg_execctrl := Top.out_sm_2_u_sm_cfg_execctrl t c.top,
    cfg_shiftctrl := Top.out_sm_2_u_sm_cfg_shiftctrl t c.top,
    cfg_pinctrl := Top.out_sm_2_u_sm_cfg_pinctrl t c.top,
    cfg_crcpoly := Top.out_sm_2_u_sm_cfg_crcpoly t c.top,
    imem_data := Top.out_sm_2_u_sm_imem_data t c.top,
    pins_in := Top.out_sm_2_u_sm_pins_in t c.top,
    pins_out_i := Top.out_sm_2_u_sm_pins_out_i t c.top,
    pins_dir_i := Top.out_sm_2_u_sm_pins_dir_i t c.top,
    irq_i := Top.out_sm_2_u_sm_irq_i t c.top,
    host_exec_we := Top.out_sm_2_u_sm_host_exec_we t c.top,
    host_exec_data := Top.out_sm_2_u_sm_host_exec_data t c.top,
    host_pc_we := Top.out_sm_2_u_sm_host_pc_we t c.top,
    host_pc_data := Top.out_sm_2_u_sm_host_pc_data t c.top,
    host_crc_we := Top.out_sm_2_u_sm_host_crc_we t c.top,
    host_crc_data := Top.out_sm_2_u_sm_host_crc_data t c.top,
    txf_we := Top.out_sm_2_u_sm_txf_we t c.top,
    txf_wdata := Top.out_sm_2_u_sm_txf_wdata t c.top,
    rxf_re := Top.out_sm_2_u_sm_rxf_re t c.top,
    fdebug_clr := Top.out_sm_2_u_sm_fdebug_clr t c.top,
    u_rx_empty := Fifo.out_empty z c.x2,
    u_rx_full := Fifo.out_full z c.x2,
    u_rx_level := Fifo.out_level z c.x2,
    u_rx_rdata := Fifo.out_rdata z c.x2,
    u_tx_empty := Fifo.out_empty z c.t2,
    u_tx_full := Fifo.out_full z c.t2,
    u_tx_level := Fifo.out_level z c.t2,
    u_tx_rdata := Fifo.out_rdata z c.t2 }

/-- Inputs for a FIFO that are all 0. The outputs of a FIFO don't depend on them. -/
def z0 : Fifo.In := ⟨0, 0, 0⟩
/-- What enters machine 0 in this clock. -/
def wa0 (e : Ext) (c : Regs) : Sm.In := smIn0 (topIn e c i0 i0 i0) z0 c
/-- What enters machine 1, which sees what machine 0 does. -/
def wa1 (e : Ext) (c : Regs) : Sm.In := smIn1 (topIn e c (wa0 e c) i0 i0) z0 c
/-- What enters machine 2, which sees what machines 0 and 1 do. -/
def wa2 (e : Ext) (c : Regs) : Sm.In := smIn2 (topIn e c (wa0 e c) (wa1 e c) i0) z0 c

/-- The levels on all wires, worked out in the order in which the modules depend on each other:
machine 0, then 1, then 2. -/
def wires (e : Ext) (c : Regs) : Wires :=
  let a0 := wa0 e c
  let a1 := wa1 e c
  let a2 := wa2 e c
  { top := topIn e c a0 a1 a2, i0 := a0, i1 := a1, i2 := a2,
    ft0 := { push := Sm0.out_u_tx_push a0 c.m0, wdata := Sm0.out_u_tx_wdata a0 c.m0, pop := Sm0.out_u_tx_pop a0 c.m0 },
    ft1 := { push := Sm1.out_u_tx_push a1 c.m1, wdata := Sm1.out_u_tx_wdata a1 c.m1, pop := Sm1.out_u_tx_pop a1 c.m1 },
    ft2 := { push := Sm2.out_u_tx_push a2 c.m2, wdata := Sm2.out_u_tx_wdata a2 c.m2, pop := Sm2.out_u_tx_pop a2 c.m2 },
    fr0 := { push := Sm0.out_u_rx_push a0 c.m0, wdata := Sm0.out_u_rx_wdata a0 c.m0, pop := Sm0.out_u_rx_pop a0 c.m0 },
    fr1 := { push := Sm1.out_u_rx_push a1 c.m1, wdata := Sm1.out_u_rx_wdata a1 c.m1, pop := Sm1.out_u_rx_pop a1 c.m1 },
    fr2 := { push := Sm2.out_u_rx_push a2 c.m2, wdata := Sm2.out_u_rx_wdata a2 c.m2, pop := Sm2.out_u_rx_pop a2 c.m2 } }

/-- Within a clock, machine 0 doesn't depend on its own outputs or on the machines after it. -/
theorem order0 (e : Ext) (c : Regs) (z : Fifo.In) (a0 a1 a2 : Sm.In) :
    smIn0 (topIn e c i0 i0 i0) z0 c = smIn0 (topIn e c a0 a1 a2) z c := by
  unfold smIn0
  simp only [TopEq.o_sm_0_u_sm_host_pc_we, TopEq.o_sm_0_u_sm_rxf_re, TopEq.o_sm_0_u_sm_restart, TopEq.o_sm_0_u_sm_host_exec_we, TopEq.o_sm_0_u_sm_imem_data, TopEq.o_sm_0_u_sm_clkdiv_restart, TopEq.o_sm_0_u_sm_host_crc_we, TopEq.o_sm_0_u_sm_pins_in, TopEq.o_sm_0_u_sm_fdebug_clr, TopEq.o_sm_0_u_sm_txf_we]
  rfl

/-- Within a clock, machine 1 depends on the outputs of machine 0, and not on its own or on those of
machine 2. -/
theorem order1 (e : Ext) (c : Regs) (z : Fifo.In) (a0 a1 a2 : Sm.In) :
    smIn1 (topIn e c a0 i0 i0) z0 c = smIn1 (topIn e c a0 a1 a2) z c := by
  unfold smIn1
  simp only [TopEq.o_sm_1_u_sm_clkdiv_restart, TopEq.o_sm_1_u_sm_host_crc_we, TopEq.o_sm_1_u_sm_pins_in, TopEq.o_sm_1_u_sm_fdebug_clr, TopEq.o_sm_1_u_sm_txf_we, TopEq.o_sm_1_u_sm_host_pc_we, TopEq.o_sm_1_u_sm_rxf_re, TopEq.o_sm_1_u_sm_restart, TopEq.o_sm_1_u_sm_host_exec_we, TopEq.o_sm_1_u_sm_imem_data]
  rfl

/-- Within a clock, machine 2 depends on the outputs of machines 0 and 1, and not on its own. -/
theorem order2 (e : Ext) (c : Regs) (z : Fifo.In) (a0 a1 a2 : Sm.In) :
    smIn2 (topIn e c a0 a1 i0) z0 c = smIn2 (topIn e c a0 a1 a2) z c := by
  unfold smIn2
  simp only [TopEq.o_sm_2_u_sm_host_pc_we, TopEq.o_sm_2_u_sm_rxf_re, TopEq.o_sm_2_u_sm_restart, TopEq.o_sm_2_u_sm_host_exec_we, TopEq.o_sm_2_u_sm_imem_data, TopEq.o_sm_2_u_sm_clkdiv_restart, TopEq.o_sm_2_u_sm_host_crc_we, TopEq.o_sm_2_u_sm_pins_in, TopEq.o_sm_2_u_sm_fdebug_clr, TopEq.o_sm_2_u_sm_txf_we]
  rfl

/-- **There is no combinational loop.** For all registers and all inputs, the connections of the
netlist have a solution. -/
theorem wired_wires (e : Ext) (c : Regs) : Wired (wires e c) c where
  i0 := order0 e c (wires e c).fr0 _ _ _
  ft0 := rfl
  fr0 := rfl
  sm_0_u_sm_crc_o := rfl
  sm_0_u_sm_fdebug := rfl
  sm_0_u_sm_imem_addr := rfl
  sm_0_u_sm_instr_o := rfl
  sm_0_u_sm_irq_o := rfl
  sm_0_u_sm_isr_cnt_o := rfl
  sm_0_u_sm_osr_cnt_o := rfl
  sm_0_u_sm_pc_o := rfl
  sm_0_u_sm_pins_dir_o := rfl
  sm_0_u_sm_pins_out_o := rfl
  sm_0_u_sm_rx_empty := rfl
  sm_0_u_sm_rx_full := rfl
  sm_0_u_sm_rx_level := rfl
  sm_0_u_sm_rxf_rdata := rfl
  sm_0_u_sm_stalled_o := rfl
  sm_0_u_sm_tx_empty := rfl
  sm_0_u_sm_tx_full := rfl
  sm_0_u_sm_tx_level := rfl
  i1 := order1 e c (wires e c).fr1 _ _ _
  ft1 := rfl
  fr1 := rfl
  sm_1_u_sm_crc_o := rfl
  sm_1_u_sm_fdebug := rfl
  sm_1_u_sm_imem_addr := rfl
  sm_1_u_sm_instr_o := rfl
  sm_1_u_sm_irq_o := rfl
  sm_1_u_sm_isr_cnt_o := rfl
  sm_1_u_sm_osr_cnt_o := rfl
  sm_1_u_sm_pc_o := rfl
  sm_1_u_sm_pins_dir_o := rfl
  sm_1_u_sm_pins_out_o := rfl
  sm_1_u_sm_rx_empty := rfl
  sm_1_u_sm_rx_full := rfl
  sm_1_u_sm_rx_level := rfl
  sm_1_u_sm_rxf_rdata := rfl
  sm_1_u_sm_stalled_o := rfl
  sm_1_u_sm_tx_empty := rfl
  sm_1_u_sm_tx_full := rfl
  sm_1_u_sm_tx_level := rfl
  i2 := order2 e c (wires e c).fr2 _ _ _
  ft2 := rfl
  fr2 := rfl
  sm_2_u_sm_crc_o := rfl
  sm_2_u_sm_fdebug := rfl
  sm_2_u_sm_imem_addr := rfl
  sm_2_u_sm_instr_o := rfl
  sm_2_u_sm_irq_o := rfl
  sm_2_u_sm_isr_cnt_o := rfl
  sm_2_u_sm_osr_cnt_o := rfl
  sm_2_u_sm_pc_o := rfl
  sm_2_u_sm_pins_dir_o := rfl
  sm_2_u_sm_pins_out_o := rfl
  sm_2_u_sm_rx_empty := rfl
  sm_2_u_sm_rx_full := rfl
  sm_2_u_sm_rx_level := rfl
  sm_2_u_sm_rxf_rdata := rfl
  sm_2_u_sm_stalled_o := rfl
  sm_2_u_sm_tx_empty := rfl
  sm_2_u_sm_tx_full := rfl
  sm_2_u_sm_tx_level := rfl

/-- One clock of the chip, as a function of its registers and of what enters it. -/
def stepR (e : Ext) (c : Regs) : Regs := nextR (wires e c) c

/-- The levels and output enables on the output pins, named as in the model. -/
def outR (c : Regs) : ChipOut :=
  { uioOut := c.top.pins_out.extractLsb' 0 8 ^^^ c.top.out_inv.extractLsb' 0 8, uioOe := c.top.pins_dir ^^^ c.top.oe_inv,
    uoOut := c.top.pins_out.extractLsb' 8 7 ^^^ c.top.out_inv.extractLsb' 8 7 }

/-- `outR` are the output ports of the top module. The one that is missing, `uo_out[0]`, is MISO and
belongs to the SPI port. -/
theorem outR_ports (t : Top.In) (c : Regs) : Top.out_uio_out t c.top = (outR c).uioOut ∧
    Top.out_uio_oe t c.top = (outR c).uioOe ∧ Top.out_uo_out t c.top = (outR c).uoOut ++ t.u_spi_miso :=
  ⟨TopEq.o_uio_out t c.top, TopEq.o_uio_oe t c.top, TopEq.o_uo_out t c.top⟩

/-- The model state that the registers hold, with the pins and the synchronizer as the registers
have them. -/
def absR (c : Regs) : ChipState := absC c (sharedR c.top) c.top.sync1 c.top.sync2

/-- If the registers hold `st`, the machines of `absR` are those of `st`. -/
theorem sm_eq {c : Regs} {st : ChipState} (h : Holds c st) (k : Nat) : (absR c).sm k = st.sm k := by
  obtain ⟨-, sh, y1, y2, -, -, -, rfl⟩ := h; rfl
/-- If the registers hold `st`, the interrupt flags in them are those of `st`. -/
theorem irq_holds {c : Regs} {st : ChipState} (h : Holds c st) : c.top.ch_irq_0 = st.shared.irq := by
  obtain ⟨-, sh, y1, y2, hs, -, -, rfl⟩ := h; exact hs.irq.symm

/-- **The output pins are the model's.** If the registers of the Verilog hold the state `st` of the
model, its output pins have the levels and directions of the model. -/
theorem outputs_eq (c : Regs) (st : ChipState) (h : Holds c st) : outR c = st.outputs := by
  obtain ⟨-, sh, y1, y2, hs, -, -, rfl⟩ := h
  have h1 : sh.pinsOut &&& 0x000FFFFF#32 = (0#12 ++ c.top.pins_out) &&& 0x000FFFFF#32 := hs.out
  have h2 : sh.pinsDir &&& 0x000000FF#32 = (0#24 ++ c.top.pins_dir) &&& 0x000000FF#32 := hs.dir
  have e1 : sh.pinsOut.extractLsb' 0 8 = c.top.pins_out.extractLsb' 0 8 := by
    revert h1; generalize sh.pinsOut = p; generalize c.top.pins_out = q; intro h1; bv_decide
  have e2 : sh.pinsOut.extractLsb' 8 7 = c.top.pins_out.extractLsb' 8 7 := by
    revert h1; generalize sh.pinsOut = p; generalize c.top.pins_out = q; intro h1; bv_decide
  have e3 : sh.pinsDir.extractLsb' 0 8 = c.top.pins_dir := by
    revert h2; generalize sh.pinsDir = p; generalize c.top.pins_dir = q; intro h2; bv_decide
  show _ = ({ uioOut := sh.pinsOut.extractLsb' 0 8 ^^^ _, uioOe := sh.pinsDir.extractLsb' 0 8 ^^^ _
              uoOut := sh.pinsOut.extractLsb' 8 7 ^^^ _ } : ChipOut)
  rw [e1, e2, e3]; rfl

/-- What else comes in during a clock, which the model doesn't mention: the SPI pins, `ena`, and
what is in the SPI port's registers while it asks for nothing. -/
structure Rest where
  spi : BitVec 3 := 0
  ena : BitVec 1 := 1
  addr : BitVec 7 := 0
  wdata : BitVec 32 := 0
  miso : BitVec 1 := 0

/-- What enters the core when the pads are at `pads` and the host does `op`. -/
def extOf (pads : BitVec 20) (op : Option HostOp) (x : Rest) : Ext where
  ui_in := pads.extractLsb' 15 5 ++ x.spi
  uio_in := pads.extractLsb' 0 8
  ena := x.ena
  addr := match op with | some (.write a _) => a | some (.read a) => a | none => x.addr
  wdata := match op with | some (.write _ v) => v | _ => x.wdata
  wr := match op with | some (.write _ _) => 1#1 | _ => 0#1
  rd := match op with | some (.read _) => 1#1 | _ => 0#1
  miso := x.miso

/-- `chip_clock` for `stepR`: after the clock the registers hold the model's next state. -/
theorem step_holds (c : Regs) (st : ChipState) (h : Holds c st) (pads : BitVec 20) (op : Option HostOp) (x : Rest) :
    Holds (stepR (extOf pads op x) c) (st.step pads op).1 := by
  apply chip_clock c (wires (extOf pads op x) c) (wired_wires _ c) st h op
  · cases op with
    | none => exact ⟨rfl, rfl⟩
    | some o => cases o with
      | read a => exact ⟨rfl, rfl, rfl⟩
      | write a v => exact ⟨rfl, rfl, rfl, rfl⟩
  · refine ⟨rfl, ?_⟩
    show pads.extractLsb' 15 5 = (pads.extractLsb' 15 5 ++ x.spi).extractLsb' 3 5
    generalize x.spi = s; bv_decide

/-! ## Runs -/

/-- `n` clocks of the chip from clock `k` on, in a loop with `env`, which sees the output pins and
sets the input pins. `ops` says what the host does in each clock. -/
def runR (ops : Nat → Option HostOp) (x : Nat → Rest) : Nat → Nat → Regs → Env → List ChipOut × Regs × Env
  | 0, _, c, env => ([], c, env)
  | n + 1, k, c, env =>
      let p := env.pads k (outR c)
      let r := runR ops x n (k + 1) (stepR (extOf p.1 (ops k) (x k)) c) p.2
      (outR c :: r.1, r.2)

/-- `n` clocks of the model from clock `k` on, in a loop with `env`, which sees the output pins and
sets the input pins. `ops` says what the host does in each clock. -/
def runM (ops : Nat → Option HostOp) : Nat → Nat → ChipState → Env → List ChipOut × ChipState × Env
  | 0, _, st, env => ([], st, env)
  | n + 1, k, st, env =>
      let p := env.pads k st.outputs
      let r := runM ops n (k + 1) (st.step p.1 (ops k)).1 p.2
      (st.outputs :: r.1, r.2)

/-- **Any number of clocks, in any of Corollary's environments.** If the registers hold the model's
state at the start, the output pins of the Verilog are the model's on every clock. At the end the
registers hold the model's state again, and the environment is the same in both. -/
theorem run_eq (ops : Nat → Option HostOp) (x : Nat → Rest) : ∀ (n k : Nat) (c : Regs) (st : ChipState) (env : Env),
    Holds c st → (runR ops x n k c env).1 = (runM ops n k st env).1 ∧
      Holds (runR ops x n k c env).2.1 (runM ops n k st env).2.1 ∧
      (runR ops x n k c env).2.2 = (runM ops n k st env).2.2
  | 0, _, _, _, _, h => ⟨rfl, h, rfl⟩
  | n + 1, k, c, st, env, h => by
      have ho := outputs_eq c st h
      have hs := step_holds c st h (env.pads k st.outputs).1 (ops k) (x k)
      have ih := run_eq ops x n (k + 1) _ _ (env.pads k st.outputs).2 hs
      unfold runR runM; dsimp only
      rw [ho]; exact ⟨congrArg (st.outputs :: ·) ih.1, ih.2⟩

end Rtl.Chip
