import Rtl.BridgeH

/-!
# Matching one clock in both models

The last step for a machine: the host's write after the machine has run, which may load a word into
the TX FIFO, set the program counter, restart the machine or clear flags. `next_eq` is the theorem
that the other files were for: whatever is in the registers and the FIFOs and whatever comes in, the
registers of `Rtl.Step` after the clock hold the state that the model reaches.
-/

set_option linter.all false

namespace Rtl.Bridge
open Corollary
open Rtl.Sm (In Regs)
open Rtl.Spec (R Ctl b ofBool hostPop envOf ctlOf workOf core due)

variable (i : In) (r : Regs) (tx rx : Fifo) (env : SMEnv) (k : BitVec 2)

/-- The TX FIFO after the clock: the machine takes a word out, then the host puts one in. -/
def txNext (tx : Fifo) : Fifo :=
  let t := if (core k i r).2.txPop then tx.drop else tx
  if b (Spec.outTxPush k i r) then t.push i.txf_wdata else t
/-- The RX FIFO after the clock: the host takes a word out, then the machine puts one in. -/
def rxNext (rx : Fifo) : Fifo := rxOf (core k i r).2 (rx1 i rx)

/-- The divider's counter agrees. A divider of 0 counts like 1. -/
theorem div_eq (dc cd : BitVec 16) :
    (if dc = 0#16 then (if cd = 0#16 then 0#16 else cd - 1#16) else dc - 1#16).toNat =
      if dc.toNat = 0 then (if cd = 0#16 then 1 else cd.toNat) - 1 else dc.toNat - 1 := by
  have hz : ∀ v : BitVec 16, v ≠ 0#16 → v.toNat ≠ 0 ∧ (v - 1#16).toNat = v.toNat - 1 := by
    intro v hv
    have h0 : v.toNat ≠ 0 := by intro h0; exact hv (BitVec.eq_of_toNat_eq (by simpa using h0))
    have := v.isLt
    exact ⟨h0, by rw [BitVec.toNat_sub]; simp; omega⟩
  by_cases h1 : dc = 0#16
  · subst h1
    by_cases h2 : cd = 0#16
    · subst h2; rfl
    · simp only [if_neg h2, if_true, BitVec.toNat_ofNat, Nat.zero_mod]; exact (hz _ h2).2
  · rw [if_neg h1, if_neg (hz _ h1).1]; exact (hz _ h1).2

/-- If the host clears no flags, no bit is set. -/
theorem fd0 (k : Nat) (hk : k < 4) : Spec.bit (0#4) k = false := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl
/-- The four bits with which the host clears the debug flags, taken out one by one. -/
theorem fdk (a u v t : Bool) :
    Spec.bit (ofBool t ++ ofBool v ++ ofBool u ++ ofBool a) 0 = a ∧
    Spec.bit (ofBool t ++ ofBool v ++ ofBool u ++ ofBool a) 1 = u ∧
    Spec.bit (ofBool t ++ ofBool v ++ ofBool u ++ ofBool a) 2 = v ∧
    Spec.bit (ofBool t ++ ofBool v ++ ofBool u ++ ofBool a) 3 = t := by
  cases a <;> cases u <;> cases v <;> cases t <;> decide

/-- The machine only takes a word if there is one. -/
theorem core_pop (h : Ports i tx rx) (hp : (core k i r).2.txPop = true) : tx.isEmpty = false := by
  have he : (envOf i).txEmpty = tx.isEmpty := by show b i.u_tx_empty = _; rw [h.txEmpty, b_ofBool]
  rw [← he]
  unfold core at hp
  split at hp
  · unfold Spec.tick at hp
    split at hp
    · exact absurd hp (by simp [workOf])
    · have ha : (Spec.attempt (envOf i) k (ctlOf r) (workOf i r)).txPop = true := by
        dsimp only at hp; split at hp <;> exact hp
      unfold Spec.attempt at ha
      have hs : ∀ (ds : BitVec 5) (s : R), (Spec.applySideSet (envOf i) ds s).txPop = s.txPop := by
        intro ds s; unfold Spec.applySideSet; split
        · split <;> rfl
        · rfl
      rw [hs] at ha
      generalize Spec.word (envOf i) (ctlOf r) = w at *
      rcases Bool.eq_false_or_eq_true (Spec.isPull w) with hw | hw
      · have h0 : w.extractLsb' 13 3 = 4#3 := by
          have := (Bool.and_eq_true _ _ ▸ hw).1; exact eq_of_beq this
        have h7 : (w.extractLsb' 7 1 == 1#1) = true := (Bool.and_eq_true _ _ ▸ hw).2
        have hnr : Spec.refills (envOf i) w (workOf i r) = false := by unfold Spec.refills; rw [hw]; rfl
        have hrs : Spec.refill (envOf i) w (workOf i r) = workOf i r := by unfold Spec.refill; rw [hnr]; rfl
        rw [hrs] at ha
        unfold Spec.execOp at ha
        simp only [h0, h7] at ha
        change (Spec.execPull _ _ _ _).txPop = true at ha
        unfold Spec.execPull at ha
        split at ha
        · exact absurd ha (by simp [workOf])
        · split at ha
          · split at ha <;> exact absurd ha (by simp [workOf])
          · rename_i h1; simpa using h1
      · rw [txPop_keep _ _ _ _ _ hw] at ha
        unfold Spec.refill at ha
        split at ha
        · rename_i h1; unfold Spec.refills at h1; simp at h1; exact h1.2
        · exact absurd ha (by simp [workOf])
  · exact absurd hp (by simp [workOf])

/-- **One clock of one machine.** For every state of the registers, every contents of the FIFOs and
every input, the registers after the clock hold the state that the model reaches with the host's
read, `stepSM` and the host's write. -/
theorem next_eq (h : Ports i tx rx) (op : MOp) (hop : Drives op i)
    (hp : env.pinsIn = i.pins_in) (hf : env.imem r.pc = i.imem_data) :
    let m := clockM (cfgM i) k.toNat env (b i.en) (shOf (workOf i r)) (preM op (absM i r tx rx))
    absM i (Spec.next k i r) (txNext i r k tx) (rxNext i r k rx) = postM op m.1 ∧
      Shared.mk (Spec.outPinsOut k i r) (Spec.outPinsDir k i r) (Spec.outIrq k i r) = m.2 := by
  -- the state after the host's read
  let o : Rest := ⟨r.div_count.toNat, b r.f_txover, b r.f_rxunder || (b i.rxf_re && b i.u_rx_empty)⟩
  have hpre : preM op (absM i r tx rx) = smOf (ctlOf r) (workOf i r) o tx (rx1 i rx) := by
    obtain ⟨-, -, -, -, -, -, h7, -, -⟩ := hop
    have hu : b i.u_rx_empty = rx.isEmpty := by rw [h.rxEmpty, b_ofBool]
    cases op with
    | rxPop =>
        have : b i.rxf_re = true := by rw [h7]; rfl
        show (if rx.isEmpty = true then _ else _) = _
        rcases Bool.eq_false_or_eq_true rx.isEmpty with he | he <;>
          simp [he, absM, smOf, o, rx1, hostPop, hu, this]
    | _ =>
        have : b i.rxf_re = false := by rw [h7]; rfl
        simp [preM, absM, smOf, o, rx1, hostPop, this]
  intro m
  have hc := core_eq i r tx rx env k h hp hf o rfl
  have hm : m = clockM (cfgM i) k.toNat env (b i.en) (shOf (workOf i r)) (smOf (ctlOf r) (workOf i r) o tx (rx1 i rx)) := by
    rw [← hpre]
  unfold clockM at hm
  dsimp only at hm hc
  rw [hc] at hm
  have hpop := core_pop i r tx rx k h
  generalize hq : core k i r = q at *
  obtain ⟨c', s'⟩ := q
  dsimp only at hm hpop
  have hdiv : (Spec.divNext i r).toNat = (if b i.en = true then
      if (smOf c' s' o (if s'.txPop then tx.drop else tx) (rxOf s' (rx1 i rx))).divCount = 0 then (cfgM i).div - 1
      else (smOf c' s' o (if s'.txPop then tx.drop else tx) (rxOf s' (rx1 i rx))).divCount - 1
    else (smOf c' s' o (if s'.txPop then tx.drop else tx) (rxOf s' (rx1 i rx))).divCount) := by
    show _ = (if b i.en = true then if r.div_count.toNat = 0 then (cfgM i).div - 1 else r.div_count.toNat - 1
      else r.div_count.toNat)
    have hdv : (cfgM i).div = if i.cfg_clkdiv = 0#16 then 1 else i.cfg_clkdiv.toNat := rfl
    unfold Spec.divNext
    rw [hdv]
    split
    · exact div_eq _ _
    · rfl
  rw [← hdiv] at hm
  refine ⟨?_, by rw [hm]; unfold Spec.outPinsOut Spec.outPinsDir Spec.outIrq; rw [hq]; rfl⟩
  rw [hm]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hop
  have hfull : b i.u_tx_full = tx.isFull := by rw [h.txFull, b_ofBool]
  have hempty : b i.u_rx_empty = rx.isEmpty := by rw [h.rxEmpty, b_ofBool]
  have hafter : (if s'.txPop then tx.drop else tx).isFull = (tx.isFull && !s'.txPop) := by
    rcases Bool.eq_false_or_eq_true s'.txPop with hx | hx <;> simp only [hx]
    · have := h.txLe; rw [full_iff, full_iff]; simp only [if_true, drop_level]; simp; omega
    · simp
  have hz4 := fd0 0 (by omega); have hz5 := fd0 1 (by omega)
  have hz6 := fd0 2 (by omega); have hz7 := fd0 3 (by omega)
  cases op with
  | none =>
      simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9
      simp [absM, smOf, ctlOf, workOf, Spec.next, hq, h1, h2, h3, h4, h5, h6, h7, h8, b0, b1, b_ofBool, postM,
        txNext, rxNext, Spec.outTxPush, hz4, hz5, hz6, hz7, o]
  | rxPop =>
      simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9
      simp [absM, smOf, ctlOf, workOf, Spec.next, hq, h1, h2, h3, h4, h5, h6, h7, h8, b0, b1, b_ofBool, postM,
        txNext, rxNext, Spec.outTxPush, hz4, hz5, hz6, hz7, o]
  | pc v =>
      simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9
      simp [absM, smOf, ctlOf, workOf, Spec.next, hq, h1, h2, h3, h4, h5, h6, h7, h8, h9, b0, b1, b_ofBool, postM,
        txNext, rxNext, Spec.outTxPush, hz4, hz5, hz6, hz7, o]
  | exec v =>
      simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9
      simp [absM, smOf, ctlOf, workOf, Spec.next, hq, h1, h2, h3, h4, h5, h6, h7, h8, h9, b0, b1, b_ofBool, postM,
        txNext, rxNext, Spec.outTxPush, hz4, hz5, hz6, hz7, o]
  | crc v =>
      simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9
      simp [absM, smOf, ctlOf, workOf, Spec.next, hq, h1, h2, h3, h4, h5, h6, h7, h8, h9, b0, b1, b_ofBool, postM,
        txNext, rxNext, Spec.outTxPush, hz4, hz5, hz6, hz7, o]
  | fdebug a u v t =>
      simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9
      obtain ⟨g0, g1, g2, g3⟩ := fdk a u v t
      simp [absM, smOf, ctlOf, workOf, Spec.next, hq, h1, h2, h3, h4, h5, h6, h7, h8, b0, b1, b_ofBool, postM,
        txNext, rxNext, Spec.outTxPush, g0, g1, g2, g3, o]
  | txPush v =>
      simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9
      rcases Bool.eq_false_or_eq_true tx.isFull with hx | hx <;>
        rcases Bool.eq_false_or_eq_true s'.txPop with hy | hy <;>
        (rw [hx, hy] at hafter
         simp [absM, smOf, ctlOf, workOf, Spec.next, hq, h1, h2, h3, h4, h5, h6, h7, h8, h9, b0, b1, b_ofBool, postM,
          txNext, rxNext, Spec.outTxPush, hz4, hz5, hz6, hz7, o, hfull, hx, hy, hafter] <;> simp_all)
  | ctrl rs cr =>
      simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9
      cases rs <;> cases cr <;>
        simp [absM, smOf, ctlOf, workOf, Spec.next, hq, h1, h2, h3, h4, h5, h6, h7, h8, b0, b1, b_ofBool, postM,
          txNext, rxNext, Spec.outTxPush, hz4, hz5, hz6, hz7, o, SMState.restart]

end Rtl.Bridge
