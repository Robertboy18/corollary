import Rtl.BridgeJ
import Rtl.SpecSimp
import Rtl.Sm0_a
import Rtl.Sm0_b
import Rtl.Sm0_c
import Rtl.Sm0_d
import Rtl.Sm0_e
import Rtl.Sm0_f
import Rtl.Sm0_g
import Rtl.Sm0_h
import Rtl.Sm1_a
import Rtl.Sm1_b
import Rtl.Sm1_c
import Rtl.Sm1_d
import Rtl.Sm1_e
import Rtl.Sm1_f
import Rtl.Sm1_g
import Rtl.Sm1_h
import Rtl.Sm2_a
import Rtl.Sm2_b
import Rtl.Sm2_c
import Rtl.Sm2_d
import Rtl.Sm2_e
import Rtl.Sm2_f
import Rtl.Sm2_g
import Rtl.Sm2_h
set_option linter.all false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-!
# One clock with both FIFOs

This puts the pieces for one machine together. The generated files `Rtl.Sm0_a` to `Rtl.Sm2_h` say
that the three copies of `corollary_sm` in the Verilog do what `Rtl.Step` says, register by
register. `Rtl.BridgeI` says that `Rtl.Step` does what the model does, and `Rtl.BridgeJ` the same
for the FIFO. `machine_clock` is the result: one clock of `corollary_sm` with its FIFOs connected is
one clock of the machine in the model.
-/

namespace Rtl.Bridge
open Corollary
open Rtl.Sm (In Regs)
open Rtl.Spec (b ofBool hostPop envOf ctlOf workOf core)

/-- Two register states are equal if all 19 registers are. -/
theorem regs_ext (p q : Regs) (h_pc : p.pc = q.pc) (h_x : p.x = q.x) (h_y : p.y = q.y) (h_isr : p.isr = q.isr) (h_osr : p.osr = q.osr) (h_crc : p.crc = q.crc) (h_isr_cnt : p.isr_cnt = q.isr_cnt) (h_osr_cnt : p.osr_cnt = q.osr_cnt) (h_delay : p.delay = q.delay) (h_exec_pending : p.exec_pending = q.exec_pending) (h_exec_valid : p.exec_valid = q.exec_valid) (h_host_exec : p.host_exec = q.host_exec) (h_irq_set_done : p.irq_set_done = q.irq_set_done) (h_stalled : p.stalled = q.stalled) (h_div_count : p.div_count = q.div_count) (h_f_txstall : p.f_txstall = q.f_txstall) (h_f_txover : p.f_txover = q.f_txover) (h_f_rxunder : p.f_rxunder = q.f_rxunder) (h_f_rxstall : p.f_rxstall = q.f_rxstall) : p = q := by
  cases p; cases q; simp_all

/-- A copy of `corollary_sm` from the Verilog with the number `k`, and the proof that each of its
registers and outputs is what `Rtl.Step` says. -/
structure Impl (k : BitVec 2) where
  next : In → Regs → Regs
  pinsOut : In → Regs → Word
  pinsDir : In → Regs → Word
  irq : In → Regs → BitVec 8
  txPop : In → Regs → BitVec 1
  rxPush : In → Regs → BitVec 1
  rxData : In → Regs → Word
  txPush : In → Regs → BitVec 1
  rxPop : In → Regs → BitVec 1
  rxfData : In → Regs → Word
  instr : In → Regs → BitVec 16
  txData : In → Regs → Word
  next_spec : ∀ i r, next i r = Spec.next k i r
  pinsOut_spec : ∀ i r, pinsOut i r = Spec.outPinsOut k i r
  pinsDir_spec : ∀ i r, pinsDir i r = Spec.outPinsDir k i r
  irq_spec : ∀ i r, irq i r = Spec.outIrq k i r
  txPop_spec : ∀ i r, txPop i r = Spec.outTxPop k i r
  rxPush_spec : ∀ i r, rxPush i r = Spec.outRxPush k i r
  rxData_spec : ∀ i r, rxData i r = Spec.outRxData k i r
  txPush_spec : ∀ i r, txPush i r = Spec.outTxPush k i r
  rxPop_spec : ∀ i r, rxPop i r = Spec.outRxPop k i r
  rxfData_spec : ∀ i r, rxfData i r = Spec.outRxfData k i r
  instr_spec : ∀ i r, instr i r = Spec.outInstr k i r
  txData_spec : ∀ i r, txData i r = i.txf_wdata

/-- The copy with `SM_ID` 0. -/
def impl0 : Impl 0#2 where
  next := Sm0.next
  pinsOut := Sm0.out_pins_out_o
  pinsDir := Sm0.out_pins_dir_o
  irq := Sm0.out_irq_o
  txPop := Sm0.out_u_tx_pop
  rxPush := Sm0.out_u_rx_push
  rxData := Sm0.out_u_rx_wdata
  txPush := Sm0.out_u_tx_push
  rxPop := Sm0.out_u_rx_pop
  rxfData := Sm0.out_rxf_rdata
  instr := Sm0.out_instr_o
  txData := Sm0.out_u_tx_wdata
  next_spec i r := regs_ext _ _ (Sm0Eq.pc i r) (Sm0Eq.x i r) (Sm0Eq.y i r) (Sm0Eq.isr i r) (Sm0Eq.osr i r) (Sm0Eq.crc i r) (Sm0Eq.isr_cnt i r) (Sm0Eq.osr_cnt i r) (Sm0Eq.delay i r) (Sm0Eq.exec_pending i r) (Sm0Eq.exec_valid i r) (Sm0Eq.host_exec i r) (Sm0Eq.irq_set_done i r) (Sm0Eq.stalled i r) (Sm0Eq.div_count i r) (Sm0Eq.f_txstall i r) (Sm0Eq.f_txover i r) (Sm0Eq.f_rxunder i r) (Sm0Eq.f_rxstall i r)
  pinsOut_spec := Sm0Eq.out_pins_out_o
  pinsDir_spec := Sm0Eq.out_pins_dir_o
  irq_spec := Sm0Eq.out_irq_o
  txPop_spec := Sm0Eq.out_u_tx_pop
  rxPush_spec := Sm0Eq.out_u_rx_push
  rxData_spec := Sm0Eq.out_u_rx_wdata
  txPush_spec := Sm0Eq.out_u_tx_push
  rxPop_spec := Sm0Eq.out_u_rx_pop
  rxfData_spec := Sm0Eq.out_rxf_rdata
  instr_spec := Sm0Eq.out_instr_o
  txData_spec _ _ := rfl

/-- The copy with `SM_ID` 1. -/
def impl1 : Impl 1#2 where
  next := Sm1.next
  pinsOut := Sm1.out_pins_out_o
  pinsDir := Sm1.out_pins_dir_o
  irq := Sm1.out_irq_o
  txPop := Sm1.out_u_tx_pop
  rxPush := Sm1.out_u_rx_push
  rxData := Sm1.out_u_rx_wdata
  txPush := Sm1.out_u_tx_push
  rxPop := Sm1.out_u_rx_pop
  rxfData := Sm1.out_rxf_rdata
  instr := Sm1.out_instr_o
  txData := Sm1.out_u_tx_wdata
  next_spec i r := regs_ext _ _ (Sm1Eq.pc i r) (Sm1Eq.x i r) (Sm1Eq.y i r) (Sm1Eq.isr i r) (Sm1Eq.osr i r) (Sm1Eq.crc i r) (Sm1Eq.isr_cnt i r) (Sm1Eq.osr_cnt i r) (Sm1Eq.delay i r) (Sm1Eq.exec_pending i r) (Sm1Eq.exec_valid i r) (Sm1Eq.host_exec i r) (Sm1Eq.irq_set_done i r) (Sm1Eq.stalled i r) (Sm1Eq.div_count i r) (Sm1Eq.f_txstall i r) (Sm1Eq.f_txover i r) (Sm1Eq.f_rxunder i r) (Sm1Eq.f_rxstall i r)
  pinsOut_spec := Sm1Eq.out_pins_out_o
  pinsDir_spec := Sm1Eq.out_pins_dir_o
  irq_spec := Sm1Eq.out_irq_o
  txPop_spec := Sm1Eq.out_u_tx_pop
  rxPush_spec := Sm1Eq.out_u_rx_push
  rxData_spec := Sm1Eq.out_u_rx_wdata
  txPush_spec := Sm1Eq.out_u_tx_push
  rxPop_spec := Sm1Eq.out_u_rx_pop
  rxfData_spec := Sm1Eq.out_rxf_rdata
  instr_spec := Sm1Eq.out_instr_o
  txData_spec _ _ := rfl

/-- The copy with `SM_ID` 2. -/
def impl2 : Impl 2#2 where
  next := Sm2.next
  pinsOut := Sm2.out_pins_out_o
  pinsDir := Sm2.out_pins_dir_o
  irq := Sm2.out_irq_o
  txPop := Sm2.out_u_tx_pop
  rxPush := Sm2.out_u_rx_push
  rxData := Sm2.out_u_rx_wdata
  txPush := Sm2.out_u_tx_push
  rxPop := Sm2.out_u_rx_pop
  rxfData := Sm2.out_rxf_rdata
  instr := Sm2.out_instr_o
  txData := Sm2.out_u_tx_wdata
  next_spec i r := regs_ext _ _ (Sm2Eq.pc i r) (Sm2Eq.x i r) (Sm2Eq.y i r) (Sm2Eq.isr i r) (Sm2Eq.osr i r) (Sm2Eq.crc i r) (Sm2Eq.isr_cnt i r) (Sm2Eq.osr_cnt i r) (Sm2Eq.delay i r) (Sm2Eq.exec_pending i r) (Sm2Eq.exec_valid i r) (Sm2Eq.host_exec i r) (Sm2Eq.irq_set_done i r) (Sm2Eq.stalled i r) (Sm2Eq.div_count i r) (Sm2Eq.f_txstall i r) (Sm2Eq.f_txover i r) (Sm2Eq.f_rxunder i r) (Sm2Eq.f_rxstall i r)
  pinsOut_spec := Sm2Eq.out_pins_out_o
  pinsDir_spec := Sm2Eq.out_pins_dir_o
  irq_spec := Sm2Eq.out_irq_o
  txPop_spec := Sm2Eq.out_u_tx_pop
  rxPush_spec := Sm2Eq.out_u_rx_push
  rxData_spec := Sm2Eq.out_u_rx_wdata
  txPush_spec := Sm2Eq.out_u_tx_push
  rxPop_spec := Sm2Eq.out_u_rx_pop
  rxfData_spec := Sm2Eq.out_rxf_rdata
  instr_spec := Sm2Eq.out_instr_o
  txData_spec _ _ := rfl

/-- When the machine puts a word into the RX FIFO, there's room for it, or the host takes one out in
the same clock. -/
theorem push_room (k : BitVec 2) (i : In) (r : Regs) (h : Spec.outRxPush k i r = 1#1) :
    i.u_rx_full = 0#1 ∨ Spec.outRxPop k i r = 1#1 := by
  revert h
  simp only [rtl_spec]
  bv_decide (config := { timeout := 600 })

/-- The machine's inputs with its two FIFOs connected. -/
def wire (i : In) (ft fr : Fifo.Regs) (ti ri : Fifo.In) : In :=
  { i with
    u_tx_empty := Fifo.out_empty ti ft, u_tx_full := Fifo.out_full ti ft
    u_tx_level := Fifo.out_level ti ft, u_tx_rdata := Fifo.out_rdata ti ft
    u_rx_empty := Fifo.out_empty ri fr, u_rx_full := Fifo.out_full ri fr
    u_rx_level := Fifo.out_level ri fr, u_rx_rdata := Fifo.out_rdata ri fr }

/-- With the FIFOs connected, the machine sees what is in them. -/
theorem ports_wire (i : In) (ft fr : Fifo.Regs) (ti ri : Fifo.In) (ht : InvF ft) (hr : InvF fr) :
    Ports (wire i ft fr ti ri) (absF ft) (absF fr) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := out_eq ti ft ht
  obtain ⟨c1, c2, c3, -, c5⟩ := out_eq ri fr hr
  exact ⟨a1, a2, a3, a4, a5, c1, c2, c3, c5⟩

/-- **One clock of a `corollary_sm` in the Verilog is one clock of the model's machine.**

`i` are the machine's inputs with its FIFOs connected (`hw`), `r` its 19 registers, and `ft` and
`fr` the registers of its two FIFOs, any values as long as the pointers fit together. `op` is what
the host does to this machine, if anything, as the wires say (`hop`). After the clock, the registers
and the FIFOs hold the state of the model after the host's read, `stepSM` and the host's write, and
the pins and interrupt flags that come out are the model's. -/
theorem machine_clock {k : BitVec 2} (M : Impl k) (i : In) (r : Regs) (ft fr : Fifo.Regs) (ti ri : Fifo.In)
    (ht : InvF ft) (hr : InvF fr) (hw : i = wire i ft fr ti ri) (op : MOp) (hop : Drives op i)
    (env : SMEnv) (hp : env.pinsIn = i.pins_in) (hf : env.imem r.pc = i.imem_data) :
    let m := clockM (cfgM i) k.toNat env (b i.en) ⟨i.pins_out_i, i.pins_dir_i, i.irq_i⟩
      (preM op (absM i r (absF ft) (absF fr)))
    let ft' := Fifo.next { push := M.txPush i r, wdata := M.txData i r, pop := M.txPop i r } ft
    let fr' := Fifo.next { push := M.rxPush i r, wdata := M.rxData i r, pop := M.rxPop i r } fr
    InvF ft' ∧ InvF fr' ∧ absM i (M.next i r) (absF ft') (absF fr') = postM op m.1 ∧
      Shared.mk (M.pinsOut i r) (M.pinsDir i r) (M.irq i r) = m.2 := by
  have hP : Ports i (absF ft) (absF fr) := by rw [hw]; exact ports_wire i ft fr ti ri ht hr
  have hN := next_eq i r (absF ft) (absF fr) env k hP op hop hp hf
  intro m ft' fr'
  have e1 : ∀ v : BitVec 1, v = 1#1 ↔ b v = true := by decide
  have hT := fifo_eq { push := M.txPush i r, wdata := M.txData i r, pop := M.txPop i r } ft ht
    (by
      intro h; apply core_pop i r (absF ft) (absF fr) k hP
      have h : M.txPop i r = 1#1 := h
      rw [M.txPop_spec, e1] at h; unfold Spec.outTxPop at h; rwa [b_ofBool] at h)
    (by
      intro h
      have h : M.txPush i r = 1#1 := h
      show _ ∨ M.txPop i r = 1#1
      rw [M.txPop_spec, e1]; rw [M.txPush_spec, e1] at h
      unfold Spec.outTxPush at h; unfold Spec.outTxPop
      rw [b_ofBool] at h ⊢
      have hf : b i.u_tx_full = (absF ft).isFull := by rw [hP.txFull, b_ofBool]
      rw [hf] at h
      simp at h; exact h.2)
  have hR := fifo_eq { push := M.rxPush i r, wdata := M.rxData i r, pop := M.rxPop i r } fr hr
    (by
      intro h
      have h : M.rxPop i r = 1#1 := h
      rw [M.rxPop_spec, e1] at h; unfold Spec.outRxPop hostPop at h
      have he : b i.u_rx_empty = (absF fr).isEmpty := by rw [hP.rxEmpty, b_ofBool]
      rw [b_ofBool, he] at h; simp at h; exact h.2)
    (by
      intro h
      have h : M.rxPush i r = 1#1 := h
      show _ ∨ M.rxPop i r = 1#1
      rw [M.rxPop_spec]; rw [M.rxPush_spec] at h
      rcases push_room k i r h with h1 | h1
      · left; rw [hP.rxFull] at h1; revert h1; cases (absF fr).isFull <;> decide
      · right; exact h1)
  refine ⟨hT.1, hR.1, ?_, ?_⟩
  · have ht' : absF ft' = txNext i r k (absF ft) := by
      show absF (Fifo.next _ ft) = _
      rw [hT.2]
      show (let t := if b (M.txPop i r) then (absF ft).drop else absF ft
            if b (M.txPush i r) then t.push (M.txData i r) else t) = _
      rw [M.txPop_spec, M.txPush_spec, M.txData_spec]
      unfold txNext; rw [show Spec.outTxPop k i r = ofBool (core k i r).2.txPop from rfl, b_ofBool]
    have hr' : absF fr' = rxNext i r k (absF fr) := by
      show absF (Fifo.next _ fr) = _
      rw [hR.2]
      show (let t := if b (M.rxPop i r) then (absF fr).drop else absF fr
            if b (M.rxPush i r) then t.push (M.rxData i r) else t) = _
      rw [M.rxPop_spec, M.rxPush_spec, M.rxData_spec]
      unfold rxNext rxOf rx1
      rw [show Spec.outRxPush k i r = ofBool (core k i r).2.rxPush from rfl,
        show Spec.outRxPop k i r = ofBool (hostPop i) from rfl, b_ofBool, b_ofBool]; rfl
    rw [ht', hr', M.next_spec]; exact hN.1
  · rw [M.pinsOut_spec, M.pinsDir_spec, M.irq_spec]; exact hN.2

/-- After a reset the registers and the FIFOs hold the state that the model starts in. -/
theorem machine_reset (i : In) : absM i Sm0.reset (absF Fifo.reset) (absF Fifo.reset) = {} ∧
    Sm1.reset = Sm0.reset ∧ Sm2.reset = Sm0.reset := ⟨rfl, rfl, rfl⟩

end Rtl.Bridge

