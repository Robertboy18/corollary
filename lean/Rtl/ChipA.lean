import Rtl.BridgeJ
set_option linter.all false

/-!
# Matching model fields to registers

`ChipState` keeps its machines, their settings and the program in arrays. The Verilog has a register
for each of them. To compare the two, `mk` writes the model's chip with its three machines, their
settings and the 32 program words listed out. This file says what an access by the host does to each
of these parts by itself, and proves it for the read half of an access (`pre_mk`). `Rtl.ChipB` has
the write half.
-/

namespace Rtl.Chip
open Corollary
open Rtl.Bridge (MOp preM postM clockM stepSM_def)

/-- The host's operation, as machine `k` sees it. -/
def opFor (k : Nat) (op : Option HostOp) : MOp :=
  match op with
  | none => .none
  | some (.read a) => if a = BitVec.ofNat 7 (20 + k) then .rxPop else .none
  | some (.write a v) =>
      if a = 0#7 then .ctrl (v.getLsbD (4 + k)) (v.getLsbD (8 + k))
      else if a = 2#7 then .fdebug (v.getLsbD k) (v.getLsbD (8 + k)) (v.getLsbD (16 + k)) (v.getLsbD (24 + k))
      else if a = BitVec.ofNat 7 (16 + k) then .txPush v
      else if a = BitVec.ofNat 7 (32 + 8 * k + 3) then .pc (v.extractLsb' 0 5)
      else if a = BitVec.ofNat 7 (32 + 8 * k + 4) then .exec (v.extractLsb' 0 16)
      else if a = BitVec.ofNat 7 (32 + 8 * k + 7) then .crc v
      else .none

/-- The settings of machine `k` after the host's operation. -/
def cfgW (k : Nat) (op : Option HostOp) (c : SMConfig) : SMConfig :=
  match op with
  | some (.write a v) =>
      { clkdiv := if a = BitVec.ofNat 7 (32 + 8 * k) then v.extractLsb' 0 16 else c.clkdiv
        exec := if a = BitVec.ofNat 7 (32 + 8 * k + 1) then ExecCtrl.ofWord v else c.exec
        shift := if a = BitVec.ofNat 7 (32 + 8 * k + 2) then ShiftCtrl.ofWord v else c.shift
        pins := if a = BitVec.ofNat 7 (32 + 8 * k + 5) then PinCtrl.ofWord v else c.pins
        crcPoly := if a = BitVec.ofNat 7 (32 + 8 * k + 6) then v else c.crcPoly }
  | _ => c

/-- Program word `j` after the host's operation. -/
def imemW (j : Nat) (op : Option HostOp) (w : BitVec 16) : BitVec 16 :=
  match op with
  | some (.write a v) => if a = BitVec.ofNat 7 (64 + j) then v.extractLsb' 0 16 else w
  | _ => w
/-- The bits that switch the machines on, after the host's operation. -/
def enW (op : Option HostOp) (w : BitVec 4) : BitVec 4 :=
  match op with | some (.write a v) => if a = 0#7 then v.extractLsb' 0 4 else w | _ => w
/-- The interrupt flags after the host's operation. One register clears flags, another one raises
them. -/
def irqW (op : Option HostOp) (w : BitVec 8) : BitVec 8 :=
  match op with
  | some (.write a v) => if a = 4#7 then w &&& ~~~(v.extractLsb' 0 8) else if a = 5#7 then w ||| v.extractLsb' 0 8 else w
  | _ => w
/-- The pin inversions after the host's operation. -/
def gpioW (op : Option HostOp) (g : GpioCfg) : GpioCfg :=
  match op with
  | some (.write a v) =>
      { oeInv := if a = 9#7 then v.extractLsb' 0 8 else g.oeInv
        outInv := if a = 10#7 then v.extractLsb' 0 15 else g.outInv
        inInv := if a = 13#7 then v.extractLsb' 0 20 else g.inInv }
  | _ => g

/-- A chip with its three machines and their settings listed out, and the program as a function. -/
def mk (s0 s1 s2 : SMState) (c0 c1 c2 : SMConfig) (im : Fin 32 → BitVec 16) (en : BitVec 4) (sh : Shared) (g : GpioCfg)
    (y1 y2 : BitVec 20) : ChipState where
  sms := #[s0, s1, s2]
  cfgs := #[c0, c1, c2]
  imem := Array.ofFn im
  enabled := en
  shared := sh
  gpio := g
  sync1 := y1
  sync2 := y2

variable (s0 s1 s2 : SMState) (c0 c1 c2 : SMConfig) (im : Fin 32 → BitVec 16) (en : BitVec 4) (sh : Shared) (g : GpioCfg)
  (y1 y2 : BitVec 20)

/-- A chip built with `mk` fetches the words of `im`. -/
theorem imemFn_mk (a : BitVec 5) :
    (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).imemFn a = im ⟨a.toNat, a.isLt⟩ := by
  have := a.isLt
  unfold ChipState.imemFn mk
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, this]

/-- **The read half of a host operation**, machine by machine. -/
theorem pre_mk (op : Option HostOp) :
    ((mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostPre op).2 =
      mk (preM (opFor 0 op) s0) (preM (opFor 1 op) s1) (preM (opFor 2 op) s2) c0 c1 c2 im en sh g y1 y2 := by
  cases op with
  | none => rfl
  | some o =>
    cases o with
    | write a v =>
        have hn : ∀ k (s : SMState), preM (opFor k (some (.write a v))) s = s := by
          intro k s; unfold opFor; dsimp only; repeat' split
          all_goals rfl
        rw [hn, hn, hn]; rfl
    | read a =>
        show ((mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).hostRead a).2 = _
        by_cases h : a = 20#7 ∨ a = 21#7 ∨ a = 22#7 ∨ a = 23#7
        · rcases h with rfl | rfl | rfl | rfl
          · show (if s0.rx.isEmpty then _ else _ : Word × ChipState).2 = mk (if s0.rx.isEmpty then _ else _) _ _ _ _ _ _ _ _ _ _ _
            split <;> rfl
          · show (if s1.rx.isEmpty then _ else _ : Word × ChipState).2 = mk _ (if s1.rx.isEmpty then _ else _) _ _ _ _ _ _ _ _ _ _
            split <;> rfl
          · show (if s2.rx.isEmpty then _ else _ : Word × ChipState).2 = mk _ _ (if s2.rx.isEmpty then _ else _) _ _ _ _ _ _ _ _ _
            split <;> rfl
          · rfl
        · have h20 : a ≠ 20#7 := fun e => h (.inl e)
          have h21 : a ≠ 21#7 := fun e => h (.inr (.inl e))
          have h22 : a ≠ 22#7 := fun e => h (.inr (.inr (.inl e)))
          have h23 : a ≠ 23#7 := fun e => h (.inr (.inr (.inr e)))
          have hr : ¬ (a.toNat ≥ 0x14 ∧ a.toNat < 0x18) := by
            intro ⟨x, y⟩
            have : a.toNat = 20 ∨ a.toNat = 21 ∨ a.toNat = 22 ∨ a.toNat = 23 := by omega
            rcases this with e | e | e | e
            · exact h20 (BitVec.eq_of_toNat_eq e)
            · exact h21 (BitVec.eq_of_toNat_eq e)
            · exact h22 (BitVec.eq_of_toNat_eq e)
            · exact h23 (BitVec.eq_of_toNat_eq e)
          have e0 : opFor 0 (some (.read a)) = .none := if_neg h20
          have e1 : opFor 1 (some (.read a)) = .none := if_neg h21
          have e2 : opFor 2 (some (.read a)) = .none := if_neg h22
          rw [e0, e1, e2]
          unfold ChipState.hostRead
          rw [if_neg hr]
          simp only [apply_ite Prod.snd]
          generalize ChipState.smOfAddr a = q
          have hq : ∀ (t : Word × ChipState), t.2 = mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2 →
              t.2 = mk (preM .none s0) (preM .none s1) (preM .none s2) c0 c1 c2 im en sh g y1 y2 := fun _ h => h
          have : ∀ (p : Prop) [Decidable p] (x y z : ChipState), x = z → y = z → (if p then x else y) = z := by
            intro p _ x y z hx hy; split <;> assumption
          repeat' (apply this; rfl)
          split <;> rfl

end Rtl.Chip
