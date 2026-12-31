import Rtl.BridgeI
import Rtl.Fifo
set_option linter.all false

/-!
# Matching a four-register FIFO to a list

In the model a FIFO is a list. In the Verilog (`corollary_fifo`) it's four registers, a read
pointer, a write pointer and a count, and the words stay where they are while the pointers go
around. `absF` reads the list off the registers, and `fifo_eq` says that a clock of the Verilog's
FIFO takes the first word off that list and puts a new one at its end. This is also where the
condition on the pointers comes from (`InvF`), which a reset sets up and every clock keeps.
-/

namespace Rtl.Bridge
open Corollary
open Rtl.Spec (b ofBool)

/-- Register `k` of the four. -/
def slot (f : Fifo.Regs) (k : BitVec 2) : Word :=
  if k = 3#2 then f.mem_3 else if k = 2#2 then f.mem_2 else if k = 1#2 then f.mem_1 else f.mem_0

/-- What is in the FIFO, the oldest word first. -/
def absF (f : Fifo.Regs) : Corollary.Fifo :=
  { data := if f.count = 0#3 then [] else if f.count = 1#3 then [slot f f.rd_ptr]
      else if f.count = 2#3 then [slot f f.rd_ptr, slot f (f.rd_ptr + 1#2)]
      else if f.count = 3#3 then [slot f f.rd_ptr, slot f (f.rd_ptr + 1#2), slot f (f.rd_ptr + 2#2)]
      else [slot f f.rd_ptr, slot f (f.rd_ptr + 1#2), slot f (f.rd_ptr + 2#2), slot f (f.rd_ptr + 3#2)] }

/-- The pointers fit together: there are at most four words, and the write pointer is that many
places ahead of the read pointer. A reset makes it so, and every clock keeps it. -/
def InvF (f : Fifo.Regs) : Prop := f.count ≤ 4#3 ∧ f.wr_ptr = f.rd_ptr + f.count.setWidth 2

/-- After a reset the pointers fit together. -/
theorem invF_reset : InvF Fifo.reset := by unfold InvF Fifo.reset; decide
/-- After a reset the FIFO is empty. -/
theorem absF_reset : absF Fifo.reset = {} := rfl

/-- A single bit is 0 or 1. -/
theorem bv1 (c : BitVec 1) : c = 0#1 ∨ c = 1#1 := by revert c; decide
/-- A count of at most 4 is one of five values. -/
theorem cnt5 (c : BitVec 3) (h : c ≤ 4#3) : c = 0#3 ∨ c = 1#3 ∨ c = 2#3 ∨ c = 3#3 ∨ c = 4#3 := by
  revert c; decide

/-- The list has as many words as the count says. -/
theorem level_eq (f : Fifo.Regs) (h : f.count ≤ 4#3) : (absF f).level = f.count.toNat := by
  unfold absF Corollary.Fifo.level
  rcases cnt5 f.count h with h | h | h | h | h <;> simp [h]
/-- The FIFO is empty if the count is 0. -/
theorem empty_eq (f : Fifo.Regs) (h : f.count ≤ 4#3) : (absF f).isEmpty = decide (f.count = 0#3) := by
  unfold absF Corollary.Fifo.isEmpty
  rcases cnt5 f.count h with h | h | h | h | h <;> simp [h]
/-- The FIFO is full if the count is 4. -/
theorem full_eq (f : Fifo.Regs) (h : f.count ≤ 4#3) : (absF f).isFull = decide (f.count = 4#3) := by
  rw [show (absF f).isFull = decide (4 ≤ (absF f).level) from rfl, level_eq f h]
  generalize f.count = c at *; revert c; decide

/-- The FIFO's outputs say what is in the list: empty, full, how many words, and the first one. -/
theorem out_eq (i : Fifo.In) (f : Fifo.Regs) (h : InvF f) :
    Fifo.out_empty i f = ofBool (absF f).isEmpty ∧ Fifo.out_full i f = ofBool (absF f).isFull ∧
    (Fifo.out_level i f).toNat = (absF f).level ∧
    ((absF f).isEmpty = false → Fifo.out_rdata i f = (absF f).peek) ∧ (absF f).level ≤ 4 := by
  refine ⟨?_, ?_, (level_eq f h.1).symm, ?_, by rw [level_eq f h.1]; exact h.1⟩
  · rw [empty_eq f h.1]; unfold Fifo.out_empty Fifo.w_empty ofBool; simp
  · rw [full_eq f h.1]; unfold Fifo.out_full ofBool
    have := h.1; generalize f.count = c at *; revert c; decide
  · intro he
    rw [empty_eq f h.1] at he
    have hp : (absF f).peek = slot f f.rd_ptr := by
      unfold absF Corollary.Fifo.peek
      rcases cnt5 f.count h.1 with h | h | h | h | h <;> simp [h] at he ⊢
    rw [hp]
    unfold Fifo.out_rdata Fifo.w_rdata slot Fifo.n290 Fifo.n300 Fifo.n310 Fifo.n320
    rcases bv2 f.rd_ptr with h | h | h | h <;> simp [h]

/-- A clock keeps the pointers together, as long as nobody takes a word from an empty FIFO or puts
one into a full one without taking one out in the same clock. -/
theorem inv_eq (i : Fifo.In) (f : Fifo.Regs) (h : InvF f) (hpop : i.pop = 1#1 → ¬ f.count = 0#3)
    (hpush : i.push = 1#1 → ¬ f.count = 4#3 ∨ i.pop = 1#1) : InvF (Fifo.next i f) := by
  unfold InvF at *
  simp only [rtl_net]
  obtain ⟨h1, h2⟩ := h
  rcases bv1 i.push with hu | hu <;> rcases bv1 i.pop with ho | ho <;> simp [hu, ho] at hpop hpush ⊢ <;>
    (generalize f.count = c at *; generalize f.rd_ptr = rd at *; simp_all; try (clear h2; revert rd c; decide))

/-- **One clock of the FIFO.** The word that is taken is the first of the list, and the new one
lands at its end, wherever the pointers are and however full the FIFO is. -/
theorem fifo_eq (i : Fifo.In) (f : Fifo.Regs) (h : InvF f)
    (hpop : i.pop = 1#1 → (absF f).isEmpty = false)
    (hpush : i.push = 1#1 → (absF f).isFull = false ∨ i.pop = 1#1) :
    InvF (Fifo.next i f) ∧
    absF (Fifo.next i f) =
      (let t := if b i.pop then (absF f).drop else absF f
       if b i.push then t.push i.wdata else t) := by
  have h1 : i.pop = 1#1 → ¬ f.count = 0#3 := by
    intro hp; have := hpop hp; rw [empty_eq f h.1] at this; simpa using this
  have h2 : i.push = 1#1 → ¬ f.count = 4#3 ∨ i.pop = 1#1 := by
    intro hp; have := hpush hp; rw [full_eq f h.1] at this; simpa using this
  refine ⟨inv_eq i f h h1 h2, ?_⟩
  obtain ⟨m3, m2, m1, m0, rd, wr, cnt⟩ := f
  obtain ⟨pu, wd, po⟩ := i
  obtain ⟨hc, hw⟩ := h
  dsimp only at hc hw h1 h2
  subst hw
  rcases bv1 pu with rfl | rfl <;> rcases bv1 po with rfl | rfl <;>
    rcases cnt5 cnt hc with rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl (h1 rfl)
    | exact absurd (h2 rfl) (by decide)
    | (rcases bv2 rd with rfl | rfl | rfl | rfl <;>
        simp [absF, slot, Corollary.Fifo.push, Corollary.Fifo.drop, b, Fifo.next, rtl_net])

end Rtl.Bridge
