import Rtl.ChipA
import Rtl.ChipW0
import Rtl.ChipW1
import Rtl.ChipW2
import Rtl.ChipW3
import Rtl.ChipW4
import Rtl.ChipW5
set_option linter.all false
set_option maxRecDepth 10000

/-!
# Host writes by chip component

A host writes one register at a time, and most writes change a single thing: a setting, a program
word, a word in a FIFO. `post_mk` says for every address and every value what each part of the chip
is afterwards. The 63 addresses from 1 to 63 have a lemma each, in the generated files `Rtl.ChipW0`
to `Rtl.ChipW5`. The program words and the unused addresses above them are treated together here.
-/

namespace Rtl.Chip
open Corollary
open Rtl.Bridge (MOp preM postM clockM stepSM_def)

variable (s0 s1 s2 : SMState) (c0 c1 c2 : SMConfig) (im : Fin 32 → BitVec 16) (en : BitVec 4) (sh : Shared) (g : GpioCfg)
  (y1 y2 : BitVec 20)

/-- Writing a program word changes that word. -/
theorem imem_write (a : BitVec 7) (w : BitVec 16) (h : 0x40 ≤ a.toNat ∧ a.toNat < 0x60) :
    (Array.ofFn im).setIfInBounds (a.toNat - 0x40) w =
      Array.ofFn (fun j : Fin 32 => if a = BitVec.ofNat 7 (64 + j) then w else im j) := by
  apply Array.ext
  · simp
  · intro i h1 h2
    have hi : i < 32 := by simpa using h2
    rw [Array.getElem_setIfInBounds (by simpa using hi)]
    simp only [Array.getElem_ofFn]
    have : (a.toNat - 64 = i) ↔ a = BitVec.ofNat 7 (64 + i) := by
      constructor
      · intro e; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega
      · intro e; rw [e, BitVec.toNat_ofNat]; omega
    by_cases hc : a.toNat - 64 = i
    · rw [if_pos hc, if_pos (this.mp hc)]
    · rw [if_neg hc, if_neg (fun e => hc (this.mpr e))]

/-- A write to an address outside of 0x40 to 0x5F leaves the program memory as it is. -/
theorem imem_keep (a : BitVec 7) (v : Word) (h : ¬ (0x40 ≤ a.toNat ∧ a.toNat < 0x60)) :
    (fun j : Fin 32 => imemW j (some (.write a v)) (im j)) = im := by
  funext j
  apply if_neg
  intro e; apply h; rw [e, BitVec.toNat_ofNat]; have := j.isLt; omega

/-- A write to address 64 or above reaches no machine, no setting and none of the shared registers. -/
theorem high (a : BitVec 7) (v : Word) (h : 64 ≤ a.toNat) :
    (∀ k, k < 3 → opFor k (some (.write a v)) = .none) ∧ (∀ k c, k < 3 → cfgW k (some (.write a v)) c = c) ∧
    enW (some (.write a v)) en = en ∧ irqW (some (.write a v)) sh.irq = sh.irq ∧ gpioW (some (.write a v)) g = g := by
  have ne : ∀ n, n < 64 → a ≠ BitVec.ofNat 7 n := by
    intro n hn e; rw [e, BitVec.toNat_ofNat] at h; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k hk; unfold opFor; dsimp only
    rw [if_neg (ne 0 (by omega)), if_neg (ne 2 (by omega)), if_neg (ne _ (by omega)), if_neg (ne _ (by omega)),
      if_neg (ne _ (by omega)), if_neg (ne _ (by omega))]
  · intro k c hk; unfold cfgW; dsimp only
    rw [if_neg (ne _ (by omega)), if_neg (ne _ (by omega)), if_neg (ne _ (by omega)), if_neg (ne _ (by omega)),
      if_neg (ne _ (by omega))]
  · exact if_neg (ne 0 (by omega))
  · unfold irqW; dsimp only; rw [if_neg (ne 4 (by omega)), if_neg (ne 5 (by omega))]
  · unfold gpioW; dsimp only; rw [if_neg (ne 9 (by omega)), if_neg (ne 10 (by omega)), if_neg (ne 13 (by omega))]

/-- `post_mk` holds for a write to any of the addresses 1 to 63. -/
theorem small (v : Word) : ∀ n, n < 64 → n ≠ 0 →
    (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite (BitVec.ofNat 7 n) v =
      mk (postM (opFor 0 (some (.write (BitVec.ofNat 7 n) v))) s0) (postM (opFor 1 (some (.write (BitVec.ofNat 7 n) v))) s1) (postM (opFor 2 (some (.write (BitVec.ofNat 7 n) v))) s2) (cfgW 0 (some (.write (BitVec.ofNat 7 n) v)) c0)
        (cfgW 1 (some (.write (BitVec.ofNat 7 n) v)) c1) (cfgW 2 (some (.write (BitVec.ofNat 7 n) v)) c2) im (enW (some (.write (BitVec.ofNat 7 n) v)) en) { sh with irq := irqW (some (.write (BitVec.ofNat 7 n) v)) sh.irq } (gpioW (some (.write (BitVec.ofNat 7 n) v)) g) y1 y2
  | 0, _, h => absurd rfl h
  | 1, _, _ => w_1 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 2, _, _ => w_2 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 3, _, _ => w_3 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 4, _, _ => w_4 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 5, _, _ => w_5 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 6, _, _ => w_6 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 7, _, _ => w_7 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 8, _, _ => w_8 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 9, _, _ => w_9 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 10, _, _ => w_10 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 11, _, _ => w_11 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 12, _, _ => w_12 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 13, _, _ => w_13 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 14, _, _ => w_14 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 15, _, _ => w_15 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 16, _, _ => w_16 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 17, _, _ => w_17 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 18, _, _ => w_18 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 19, _, _ => w_19 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 20, _, _ => w_20 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 21, _, _ => w_21 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 22, _, _ => w_22 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 23, _, _ => w_23 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 24, _, _ => w_24 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 25, _, _ => w_25 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 26, _, _ => w_26 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 27, _, _ => w_27 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 28, _, _ => w_28 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 29, _, _ => w_29 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 30, _, _ => w_30 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 31, _, _ => w_31 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 32, _, _ => w_32 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 33, _, _ => w_33 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 34, _, _ => w_34 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 35, _, _ => w_35 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 36, _, _ => w_36 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 37, _, _ => w_37 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 38, _, _ => w_38 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 39, _, _ => w_39 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 40, _, _ => w_40 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 41, _, _ => w_41 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 42, _, _ => w_42 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 43, _, _ => w_43 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 44, _, _ => w_44 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 45, _, _ => w_45 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 46, _, _ => w_46 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 47, _, _ => w_47 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 48, _, _ => w_48 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 49, _, _ => w_49 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 50, _, _ => w_50 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 51, _, _ => w_51 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 52, _, _ => w_52 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 53, _, _ => w_53 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 54, _, _ => w_54 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 55, _, _ => w_55 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 56, _, _ => w_56 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 57, _, _ => w_57 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 58, _, _ => w_58 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 59, _, _ => w_59 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 60, _, _ => w_60 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 61, _, _ => w_61 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 62, _, _ => w_62 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | 63, _, _ => w_63 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
  | n + 64, h, _ => absurd h (by omega)

/-- `post_mk` for address 0, the register that switches the machines on. -/
theorem w_0 (v : Word) : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 0#7 v =
    mk (postM (opFor 0 (some (.write 0#7 v))) s0) (postM (opFor 1 (some (.write 0#7 v))) s1)
      (postM (opFor 2 (some (.write 0#7 v))) s2) (cfgW 0 (some (.write 0#7 v)) c0) (cfgW 1 (some (.write 0#7 v)) c1)
      (cfgW 2 (some (.write 0#7 v)) c2) im (enW (some (.write 0#7 v)) en)
      { sh with irq := irqW (some (.write 0#7 v)) sh.irq } (gpioW (some (.write 0#7 v)) g) y1 y2 := by
  have e : ∀ (n k : Nat), k < 4 → (v.extractLsb' n 4).getLsbD k = v.getLsbD (n + k) := by
    intro n k hk; simp [hk]
  have key : (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite 0#7 v =
      mk (postM (.ctrl ((v.extractLsb' 4 4).getLsbD 0) ((v.extractLsb' 8 4).getLsbD 0)) s0)
        (postM (.ctrl ((v.extractLsb' 4 4).getLsbD 1) ((v.extractLsb' 8 4).getLsbD 1)) s1)
        (postM (.ctrl ((v.extractLsb' 4 4).getLsbD 2) ((v.extractLsb' 8 4).getLsbD 2)) s2)
        c0 c1 c2 im (v.extractLsb' 0 4) sh g y1 y2 := rfl
  rw [key, e 4 0 (by omega), e 4 1 (by omega), e 4 2 (by omega), e 8 0 (by omega), e 8 1 (by omega), e 8 2 (by omega)]
  rfl

/-- **The write half of a host operation**, part by part. -/
theorem post_mk (op : Option HostOp) :
    (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostPost op =
      mk (postM (opFor 0 op) s0) (postM (opFor 1 op) s1) (postM (opFor 2 op) s2) (cfgW 0 op c0) (cfgW 1 op c1)
        (cfgW 2 op c2) (fun j => imemW j op (im j)) (enW op en) { sh with irq := irqW op sh.irq } (gpioW op g) y1 y2 := by
  cases op with
  | none => rfl
  | some o =>
    cases o with
    | read a =>
        have hn : ∀ k (s : SMState), postM (opFor k (some (.read a))) s = s := by
          intro k s; unfold opFor; dsimp only; split <;> rfl
        rw [hn, hn, hn]; rfl
    | write a v =>
        show (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostWrite a v = _
        have ha : a = BitVec.ofNat 7 a.toNat := by simp
        by_cases h : a.toNat < 64
        · rw [imem_keep im a v (by omega)]
          by_cases h0 : a = 0#7
          · subst h0; exact w_0 s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v
          · have := small s0 s1 s2 c0 c1 c2 im en sh g y1 y2 v a.toNat h (fun e => h0 (by rw [ha, e]))
            rwa [← ha] at this
        · have h64 : 64 ≤ a.toNat := by omega
          obtain ⟨p1, p2, p3, p4, p5⟩ := high en sh g a v h64
          rw [p1 0 (by omega), p1 1 (by omega), p1 2 (by omega), p2 0 _ (by omega), p2 1 _ (by omega), p2 2 _ (by omega),
            p3, p4, p5]
          have ne : ∀ n, n < 64 → a ≠ BitVec.ofNat 7 n := by
            intro n hn e; rw [e, BitVec.toNat_ofNat] at h64; omega
          unfold ChipState.hostWrite
          rw [if_neg (show ¬ a = Reg.ctrl from ne 0 (by omega)), if_neg (show ¬ a = Reg.fdebug from ne 2 (by omega)),
            if_neg (show ¬ a = Reg.irq from ne 4 (by omega)), if_neg (show ¬ a = Reg.irqForce from ne 5 (by omega)),
            if_neg (show ¬ a = Reg.gpioOeInv from ne 9 (by omega)), if_neg (show ¬ a = Reg.gpioOutInv from ne 10 (by omega)),
            if_neg (show ¬ a = Reg.gpioInInv from ne 13 (by omega)),
            if_neg (show ¬ (a.toNat ≥ 0x10 ∧ a.toNat < 0x14) by omega)]
          by_cases h1 : a.toNat < 96
          · rw [if_pos (show a.toNat ≥ 0x40 ∧ a.toNat < 0x60 by omega)]
            have key := imem_write im a (v.extractLsb' 0 16) (by omega)
            show ({ (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2) with imem := (Array.ofFn im).setIfInBounds (a.toNat - 0x40) (v.extractLsb' 0 16) } : ChipState) = _
            rw [key]; rfl
          · rw [if_neg (show ¬ (a.toNat ≥ 0x40 ∧ a.toNat < 0x60) by omega), imem_keep im a v (by omega)]
            have : ChipState.smOfAddr a = none := if_pos (by omega)
            rw [this]; rfl

end Rtl.Chip
