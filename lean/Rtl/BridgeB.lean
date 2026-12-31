import Rtl.BridgeA
set_option linter.all false

/-!
# Matching states and basic instructions

To compare the two we first have to say which model state belongs to which registers. `smOf` and
`shOf` do that for a machine and the shared pins, `cfgOf` for the settings and `resOf` for what an
instruction did. Then come the instructions `jmp`, `wait`, `set`, `irq` and `push`. The other ones
are in `Rtl.BridgeC` and `Rtl.BridgeD`.
-/

namespace Rtl.Bridge
open Corollary
open Rtl.Spec (R Ctl)
/-- What a machine reads during an execution cycle, in `Rtl.Spec`. -/
abbrev E := Rtl.Spec.Env

/-- The model's settings that belong to `e`. -/
def cfgOf (e : E) (d : BitVec 16) : SMConfig where
  clkdiv := d
  exec := { wrapBottom := e.wrapBottom, wrapTop := e.wrapTop, jmpPin := e.jmpPin, sideEn := e.sideEn,
            sidePindir := e.sidePindir, statusSel := e.statusSel, statusN := e.statusN }
  shift := { autopush := e.autopush, autopull := e.autopull, inShiftRight := e.inRight,
             outShiftRight := e.outRight, pushThresh := e.pushThresh, pullThresh := e.pullThresh,
             crcIn := e.crcIn, crcOut := e.crcOut, crcRight := e.crcRight }
  pins := { outBase := e.outBase, setBase := e.setBase, sidesetBase := e.sidesetBase,
            inBase := e.inBase, outCount := e.outCount, setCount := e.setCount,
            sidesetCount := e.sidesetCount }
  crcPoly := e.crcPoly

/-- The parts of the model's machine that `SM.tick` leaves alone. -/
structure Rest where
  div : Nat
  txOver : Bool
  rxUnder : Bool

/-- The model's machine with the registers `c` and `s` and the rest `o`, and with `tx` and `rx` as
its FIFOs. -/
def smOf (c : Ctl) (s : R) (o : Rest) (tx rx : Fifo) : SMState where
  pc := c.pc
  x := s.x
  y := s.y
  isr := s.isr
  osr := s.osr
  isrCnt := s.isrCnt.toNat
  osrCnt := s.osrCnt.toNat
  delay := c.delay.toNat
  execPending := if c.execValid then some c.execPending else none
  hostExec := c.hostExec
  irqSetDone := s.irqSetDone
  stalled := c.stalled
  tx := tx
  rx := rx
  divCount := o.div
  crc := s.crc
  txOver := o.txOver
  rxUnder := o.rxUnder
  rxStall := s.rxStall
  txStall := s.txStall

/-- The model's shared pins and interrupt flags that belong to these registers. -/
def shOf (s : R) : Shared := { pinsOut := s.pinsOut, pinsDir := s.pinsDir, irq := s.irq }

/-- The RX FIFO after the machine has put its word in, if it has one. -/
def rxOf (s : R) (rx : Fifo) : Fifo := if s.rxPush then rx.push s.rxData else rx

/-- What an instruction did, as the model's `ExecResult`. `tx` is the TX FIFO after the machine has
taken its word. -/
def resOf (c : Ctl) (r : R) (o : Rest) (tx rx : Fifo) : ExecResult where
  s := smOf c r o tx (rxOf r rx)
  sh := shOf r
  stalled := r.stalled
  jumpTo := if r.jump then some r.jumpTo else none
  execNext := if r.exec then some r.execNext else none

/-- Nothing has happened yet in this cycle. -/
structure Fresh (s : R) : Prop where
  stalled : s.stalled = false
  jump : s.jump = false
  exec : s.exec = false
  rxPush : s.rxPush = false

/-- Three bits have one of eight values. -/
theorem bv3 (c : BitVec 3) : c = 0#3 ∨ c = 1#3 ∨ c = 2#3 ∨ c = 3#3 ∨ c = 4#3 ∨ c = 5#3 ∨ c = 6#3 ∨ c = 7#3 := by
  revert c; decide
/-- Two bits have one of four values. -/
theorem bv2 (c : BitVec 2) : c = 0#2 ∨ c = 1#2 ∨ c = 2#2 ∨ c = 3#2 := by revert c; decide

/-- How many pins `out` writes agrees. -/
theorem outCount_toNat (e : E) : (Spec.outCount e).toNat = min e.outCount.toNat 32 := by
  unfold Spec.outCount; generalize e.outCount = v; revert v; decide
/-- How many pins `set` writes agrees. -/
theorem setCount_toNat (e : E) : (Spec.setCount e).toNat = min e.setCount.toNat 5 := by
  unfold Spec.setCount; generalize e.setCount = v; revert v; decide
/-- How many pins side-set writes agrees. -/
theorem sideCount_toNat (e : E) : (Spec.sideCount e).toNat = min e.sidesetCount.toNat 5 := by
  unfold Spec.sideCount; generalize e.sidesetCount = v; revert v; decide

variable (e : E) (d : BitVec 16) (c : Ctl) (s : R) (o : Rest) (tx rx : Fifo) (env : SMEnv)

/-- `out pins` writes the same pins. -/
theorem writeOut_eq (v p : Word) :
    Spec.writePins e.outBase (Spec.outCount e) v p = writeOutPins (cfgOf e d) v p := by
  rw [writePins_eq _ _ (by rw [outCount_toNat]; omega), outCount_toNat]; rfl
/-- `set pins` writes the same pins. -/
theorem writeSet_eq (v p : Word) :
    Spec.writePins e.setBase (Spec.setCount e) v p = writeSetPins (cfgOf e d) v p := by
  rw [writePins_eq _ _ (by rw [setCount_toNat]; omega), setCount_toNat]; rfl

/-- An `if` on a condition and an `if` on its truth value are the same. -/
theorem ite_decide {α : Type} (p : Prop) [Decidable p] (x y : α) :
    (if decide p = true then x else y) = if p then x else y := by by_cases h : p <;> simp [h]

/-- A `jmp` does the same on both sides, in `Rtl.Spec` and in the model. -/
theorem execJmp_eq (hf : Fresh s) (hp : env.pinsIn = e.pinsIn) (k : BitVec 3) (a : BitVec 5) :
    execJmp (cfgOf e d) env (shOf s) (smOf c s o tx rx) (JmpCond.ofBits k) a =
      resOf c (Spec.execJmp e s k a) o tx rx := by
  obtain ⟨h1, h2, h3, h4⟩ := hf
  have ho : decide (s.osrCnt < Spec.thr e.pullThresh) = decide (s.osrCnt.toNat < thresh e.pullThresh) :=
    decide_eq_decide.mpr (by rw [BitVec.lt_def, thr_toNat])
  rcases bv3 k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · show ExecResult.mk _ _ _ _ _ = _; simp [resOf, smOf, shOf, rxOf, Spec.execJmp, h1, h3, h4]
  · show ExecResult.mk _ _ _ _ _ = _
    by_cases hx : s.x = 0#32 <;> simp [hx, resOf, smOf, shOf, rxOf, Spec.execJmp, h1, h3, h4]
  · show ExecResult.mk _ _ _ _ _ = _
    by_cases hx : s.x = 0#32 <;> simp [hx, resOf, smOf, shOf, rxOf, Spec.execJmp, h1, h3, h4]
  · show ExecResult.mk _ _ _ _ _ = _
    by_cases hx : s.y = 0#32 <;> simp [hx, resOf, smOf, shOf, rxOf, Spec.execJmp, h1, h3, h4]
  · show ExecResult.mk _ _ _ _ _ = _
    by_cases hx : s.y = 0#32 <;> simp [hx, resOf, smOf, shOf, rxOf, Spec.execJmp, h1, h3, h4]
  · show ExecResult.mk _ _ _ _ _ = _
    by_cases hx : s.x = s.y <;> simp [hx, resOf, smOf, shOf, rxOf, Spec.execJmp, h1, h3, h4]
  · show ExecResult.mk _ _ _ _ _ = _
    simp [resOf, smOf, shOf, rxOf, Spec.execJmp, h1, h3, h4, hp, cfgOf, readPin_eq]
  · show ExecResult.mk _ _ _ _ _ = _
    by_cases hx : s.osrCnt.toNat < thresh e.pullThresh <;>
      simp [hx, ho, resOf, smOf, shOf, rxOf, Spec.execJmp, h1, h3, h4, cfgOf]

/-- A `wait` does the same on both sides. -/
theorem execWait_eq (hf : Fresh s) (hp : env.pinsIn = e.pinsIn) (k : BitVec 2) (p : Bool)
    (r : BitVec 2) (a : BitVec 5) :
    execWait (cfgOf e d) k.toNat env (shOf s) (smOf c s o tx rx) p (WaitSrc.ofBits r) a =
      resOf c (Spec.execWait e k s p r a) o tx rx := by
  obtain ⟨h1, h2, h3, h4⟩ := hf
  rcases bv2 r with rfl | rfl | rfl | rfl
  · rw [show WaitSrc.ofBits 0#2 = .gpio from rfl]
    simp [execWait, resOf, smOf, shOf, rxOf, Spec.execWait, h2, h3, h4, hp, readPin_eq]
  · rw [show WaitSrc.ofBits 1#2 = .pin from rfl]
    simp [execWait, resOf, smOf, shOf, rxOf, Spec.execWait, h2, h3, h4, hp, readPin_add, cfgOf]
  · rw [show WaitSrc.ofBits 2#2 = .irq from rfl]
    simp only [execWait, Spec.execWait, flag_eq, clearFlag_eq, irqIndex_eq, shOf]
    generalize irqIndex k.toNat a = q
    rcases Bool.eq_false_or_eq_true (s.irq.getLsbD q) with hg | hg <;> cases p <;>
      simp [hg, resOf, smOf, shOf, rxOf, h1, h2, h3, h4]
  · rw [show WaitSrc.ofBits 3#2 = .reserved3 from rfl]
    simp [execWait, resOf, smOf, shOf, rxOf, Spec.execWait, h1, h2, h3, h4]

/-- A `set` does the same on both sides. -/
theorem execSet_eq (hf : Fresh s) (k : BitVec 3) (a : BitVec 5) :
    execSet (cfgOf e d) (shOf s) (smOf c s o tx rx) (SetDst.ofBits k) a =
      resOf c (Spec.execSet e s k a) o tx rx := by
  obtain ⟨h1, h2, h3, h4⟩ := hf
  rcases bv3 k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [execSet, SetDst.ofBits, resOf, smOf, shOf, rxOf, Spec.execSet, h1, h2, h3, h4, writeSet_eq e d]

/-- An `irq` does the same on both sides. -/
theorem execIrq_eq (hf : Fresh s) (k : BitVec 2) (cl w : Bool) (a : BitVec 5) :
    execIrq k.toNat (shOf s) (smOf c s o tx rx) cl w a =
      resOf c (Spec.execIrq k s cl w a) o tx rx := by
  obtain ⟨h1, h2, h3, h4⟩ := hf
  simp only [execIrq, Spec.execIrq, flag_eq, clearFlag_eq, setFlag_eq, irqIndex_eq, shOf]
  cases cl <;> cases w <;> cases hd : s.irqSetDone <;> simp [hd, resOf, smOf, shOf, rxOf, h1, h2, h3, h4]
  split <;> simp [hd, resOf, smOf, shOf, rxOf, h1, h2, h3, h4]

/-- A `push` does the same on both sides. -/
theorem execPush_eq (hf : Fresh s) (hrx : e.rxFull = rx.isFull) (f b : Bool) :
    execPush (cfgOf e d) (shOf s) (smOf c s o tx rx) f b =
      resOf c (Spec.execPush e s f b) o tx rx := by
  obtain ⟨h1, h2, h3, h4⟩ := hf
  have hlt : decide (s.isrCnt < Spec.thr e.pushThresh) = decide (s.isrCnt.toNat < thresh e.pushThresh) :=
    decide_eq_decide.mpr (by rw [BitVec.lt_def, thr_toNat])
  simp only [execPush, Spec.execPush, hlt, hrx, smOf, cfgOf]
  rcases Bool.eq_false_or_eq_true rx.isFull with hr | hr <;>
    by_cases hc : s.isrCnt.toNat < thresh e.pushThresh <;> cases f <;> cases b <;>
    simp [hc, hr, resOf, smOf, shOf, rxOf, h1, h2, h3, h4]

end Rtl.Bridge
