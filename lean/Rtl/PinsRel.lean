import Std.Tactic.BVDecide
import Rtl.BridgeH
set_option linter.all false

/-!
# Out-of-range pins

The model keeps 32 bits of pin levels and 32 of pin directions. The Verilog keeps 20 and 8, because
the chip has no more pins. So the two can differ in the bits above, and this file shows that it
doesn't matter: what the model does to the pins in a mask, to the interrupt flags and to a machine
doesn't depend on the bits outside that mask.
-/

namespace Rtl.Chip
open Corollary
open Rtl.Bridge (clockM commitM attemptM tick_def)

/-- Shared states that agree on the pins in the masks `mo` (levels) and `md` (directions) and on the
interrupt flags. -/
structure Same (mo md : Word) (a b : Shared) : Prop where
  out : a.pinsOut &&& mo = b.pinsOut &&& mo
  dir : a.pinsDir &&& md = b.pinsDir &&& md
  irq : a.irq = b.irq

/-- Two results of an instruction that agree in this sense. -/
structure SameR (mo md : Word) (p q : ExecResult) : Prop where
  s : p.s = q.s
  sh : Same mo md p.sh q.sh
  stalled : p.stalled = q.stalled
  jumpTo : p.jumpTo = q.jumpTo
  execNext : p.execNext = q.execNext

variable {mo md : Word}

/-- A state agrees with itself. -/
theorem Same.refl (a : Shared) : Same mo md a a := ⟨rfl, rfl, rfl⟩
/-- If `a` agrees with `b` and `b` with `c`, then `a` agrees with `c`. -/
theorem Same.trans {a b c : Shared} (h : Same mo md a b) (g : Same mo md b c) : Same mo md a c :=
  ⟨h.out.trans g.out, h.dir.trans g.dir, h.irq.trans g.irq⟩

/-- An `if` between results that agree. -/
theorem SameR.ite {c : Prop} [Decidable c] {p q p' q' : ExecResult} (h : c → SameR mo md p q)
    (h' : ¬ c → SameR mo md p' q') : SameR mo md (if c then p else p') (if c then q else q') := by
  split
  · exact h ‹_›
  · exact h' ‹_›
/-- An `if` between states that agree. -/
theorem Same.ite {c : Prop} [Decidable c] {p q p' q' : Shared} (h : Same mo md p q) (h' : Same mo md p' q') :
    Same mo md (if c then p else p') (if c then q else q') := by split <;> assumption

/-- If two pin registers agree in the mask `m`, they still do after the same pins are written. -/
theorem writePins_same (m p q v : Word) (b : BitVec 5) (c : Nat) (h : p &&& m = q &&& m) :
    writePins b c v p &&& m = writePins b c v q &&& m := by
  unfold writePins
  generalize (lowMask c).rotateLeft b.toNat = k
  generalize v.rotateLeft b.toNat = w
  dsimp only
  bv_decide

/-- If two shared states agree, any instruction does the same to them, and they still agree. -/
theorem execOp_same (cfg : SMConfig) (k : Nat) (env : SMEnv) (a b : Shared) (s : SMState) (h : Same mo md a b) (op : Op) :
    SameR mo md (execOp cfg k env a s op) (execOp cfg k env b s op) := by
  obtain ⟨po, pd, fl⟩ := a
  obtain ⟨po', pd', fl'⟩ := b
  obtain ⟨h1, h2, h3⟩ := h
  dsimp only at h1 h2 h3
  subst h3
  have hs : Same mo md ⟨po, pd, fl⟩ ⟨po', pd', fl⟩ := ⟨h1, h2, rfl⟩
  have w1 := fun b c v => writePins_same mo po po' v b c h1
  have w2 := fun b c v => writePins_same md pd pd' v b c h2
  cases op with
  | jmp c t => cases c <;> exact ⟨rfl, hs, rfl, rfl, rfl⟩
  | wait pol src idx =>
      cases src
      · exact ⟨rfl, hs, rfl, rfl, rfl⟩
      · exact ⟨rfl, hs, rfl, rfl, rfl⟩
      · show SameR mo md (execWait cfg k env ⟨po, pd, fl⟩ s pol .irq idx) (execWait cfg k env ⟨po', pd', fl⟩ s pol .irq idx)
        unfold execWait; dsimp only
        apply SameR.ite
        · intro _; exact ⟨rfl, hs, rfl, rfl, rfl⟩
        · intro _; apply SameR.ite
          · intro _; exact ⟨rfl, ⟨h1, h2, rfl⟩, rfl, rfl, rfl⟩
          · intro _; exact ⟨rfl, hs, rfl, rfl, rfl⟩
      · exact ⟨rfl, hs, rfl, rfl, rfl⟩
  | in_ src n =>
      show SameR mo md (execIn _ _ _ _ _ _) (execIn _ _ _ _ _ _)
      unfold execIn; dsimp only
      repeat' (apply SameR.ite <;> intro _)
      all_goals exact ⟨rfl, hs, rfl, rfl, rfl⟩
  | out dst n =>
      show SameR mo md (execOut _ _ _ _ _) (execOut _ _ _ _ _)
      unfold execOut; dsimp only
      apply SameR.ite <;> intro _
      · exact ⟨rfl, hs, rfl, rfl, rfl⟩
      · cases dst
        case pins => exact ⟨rfl, ⟨w1 _ _ _, h2, rfl⟩, rfl, rfl, rfl⟩
        case pindirs => exact ⟨rfl, ⟨h1, w2 _ _ _, rfl⟩, rfl, rfl, rfl⟩
        all_goals exact ⟨rfl, hs, rfl, rfl, rfl⟩
  | push f bl low =>
      show SameR mo md (execPush _ _ _ _ _) (execPush _ _ _ _ _)
      unfold execPush
      repeat' (apply SameR.ite <;> intro _)
      all_goals exact ⟨rfl, hs, rfl, rfl, rfl⟩
  | pull f bl low =>
      show SameR mo md (execPull _ _ _ _ _) (execPull _ _ _ _ _)
      unfold execPull
      repeat' (apply SameR.ite <;> intro _)
      all_goals exact ⟨rfl, hs, rfl, rfl, rfl⟩
  | mov dst o src =>
      cases dst
      case pins => exact ⟨rfl, ⟨w1 _ _ _, h2, rfl⟩, rfl, rfl, rfl⟩
      all_goals exact ⟨rfl, hs, rfl, rfl, rfl⟩
  | irq x c w idx =>
      show SameR mo md (execIrq _ _ _ _ _ _) (execIrq _ _ _ _ _ _)
      unfold execIrq; dsimp only
      repeat' (apply SameR.ite <;> intro _)
      all_goals exact ⟨rfl, ⟨h1, h2, rfl⟩, rfl, rfl, rfl⟩
  | set dst d =>
      cases dst
      case pins => exact ⟨rfl, ⟨w1 _ _ _, h2, rfl⟩, rfl, rfl, rfl⟩
      case pindirs => exact ⟨rfl, ⟨h1, w2 _ _ _, rfl⟩, rfl, rfl, rfl⟩
      all_goals exact ⟨rfl, hs, rfl, rfl, rfl⟩

/-- If two shared states agree, they still do after side-set. -/
theorem sideSet_same (cfg : SMConfig) (d : DsSplit) (a b : Shared) (h : Same mo md a b) :
    Same mo md (applySideSet cfg d a) (applySideSet cfg d b) := by
  unfold applySideSet; dsimp only
  apply Same.ite
  · apply Same.ite
    · exact ⟨h.out, writePins_same _ _ _ _ _ _ h.dir, h.irq⟩
    · exact ⟨writePins_same _ _ _ _ _ _ h.out, h.dir, h.irq⟩
  · exact h

/-- From two shared states that agree, an execution cycle leads to the same machine, and they still
agree. -/
theorem tick_same (cfg : SMConfig) (k : Nat) (env : SMEnv) (a b : Shared) (s : SMState) (h : Same mo md a b) :
    (SM.tick cfg k env a s).1 = (SM.tick cfg k env b s).1 ∧
    Same mo md (SM.tick cfg k env a s).2 (SM.tick cfg k env b s).2 := by
  rw [tick_def, tick_def]
  by_cases hd : s.delay > 0 ∧ ¬ s.hostExec = true
  · rw [if_pos hd, if_pos hd]; exact ⟨rfl, h⟩
  · rw [if_neg hd, if_neg hd]
    generalize (if Rtl.Bridge.isPull (s.currentWord env) then s else autopullRefill cfg s) = s1
    generalize s.currentWord env = w
    have hx := execOp_same cfg k env a b s1 h (decodeOp w)
    have hy := sideSet_same cfg (splitDs cfg (w.extractLsb' 8 5)) _ _ hx.sh
    unfold attemptM
    revert hx hy
    generalize execOp cfg k env a s1 (decodeOp w) = p
    generalize execOp cfg k env b s1 (decodeOp w) = q
    intro hx hy
    obtain ⟨ps, psh, p1, p2, p3⟩ := p
    obtain ⟨qs, qsh, q1, q2, q3⟩ := q
    obtain ⟨e1, e2, e3, e4, e5⟩ := hx
    dsimp only at e1 e3 e4 e5 hy ⊢
    subst e1 e3 e4 e5
    unfold commitM
    cases p1
    · exact ⟨rfl, hy⟩
    · exact ⟨rfl, hy⟩

/-- **Bits of the pin registers outside the masks don't matter**, for one machine and one clock. -/
theorem clockM_same (cfg : SMConfig) (k : Nat) (env : SMEnv) (en : Bool) (a b : Shared) (s : SMState)
    (h : Same mo md a b) :
    (clockM cfg k env en a s).1 = (clockM cfg k env en b s).1 ∧
    Same mo md (clockM cfg k env en a s).2 (clockM cfg k env en b s).2 := by
  obtain ⟨h1, h2⟩ := tick_same cfg k env a b s h
  unfold clockM; dsimp only
  by_cases hc : (s.hostExec || (en && decide (s.divCount = 0))) = true
  · rw [if_pos hc, if_pos hc, h1]; exact ⟨rfl, h2⟩
  · rw [if_neg hc, if_neg hc]; exact ⟨rfl, h⟩

end Rtl.Chip
