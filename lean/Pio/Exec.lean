import Corollary.Chip
import Pio.Spec

/-!
# One instruction on both machines

`Config.chip` is the configuration that `tools/pio2corollary.py` writes for a configuration of the
RP2040, and `Config.Fits` says for which ones it does so: whole clock dividers, FIFOs that aren't
joined, a STATUS_N of three bits, and counts within the datasheet's ranges. `read` reads the
registers of a machine of Corollary as those of the RP2040.

The theorems compare one attempt at an instruction, for every value of its fields to which the
datasheet gives a meaning. Both machines come to the same outcome (`Meets`), with the same registers
and the same writes to pins and flags. `exec_eq` in `Pio/Tick.lean` puts them together for every
word of 16 bits.
-/

namespace Pio

open Corollary (SMState SMConfig SMEnv)

/-! ## Configuration and registers -/

/-- The registers of Corollary for a configuration of the RP2040, as `tools/pio2corollary.py` writes
them. SIDESET_COUNT of the RP2040 includes the enable bit, and the chip's doesn't. -/
def Config.chip (c : Config) : SMConfig where
  clkdiv := c.clkdivInt
  exec :=
    { wrapBottom := c.wrapBottom, wrapTop := c.wrapTop, jmpPin := c.jmpPin, sideEn := c.sideEn, sidePindir := c.sidePindir
      statusSel := c.statusSel, statusN := c.statusN.setWidth 3 }
  shift :=
    { autopush := c.autopush, autopull := c.autopull, inShiftRight := c.inShiftdir, outShiftRight := c.outShiftdir
      pushThresh := c.pushThresh, pullThresh := c.pullThresh }
  pins :=
    { outBase := c.outBase, setBase := c.setBase, sidesetBase := c.sidesetBase, inBase := c.inBase, outCount := c.outCount
      setCount := c.setCount, sidesetCount := c.sidesetCount - (if c.sideEn then 1 else 0) }

/-- What Corollary needs of a configuration: a clock divider without a fraction that is not 65536,
FIFOs that are not joined and a STATUS_N of at most 7. The last four conditions are the datasheet's
own ranges (table 395): at most five side-set bits, the enable bit is one of them, at most five pins
for `SET`, and at most 32 for `OUT`. -/
def Config.Fits (c : Config) : Prop :=
  c.clkdivInt ≠ 0 ∧ c.clkdivFrac = 0 ∧ c.fjoinTx = false ∧ c.fjoinRx = false ∧ c.statusN.toNat ≤ 7 ∧
    c.sidesetCount.toNat ≤ 5 ∧ (c.sideEn = true → c.sidesetCount ≠ 0) ∧ c.setCount.toNat ≤ 5 ∧ c.outCount.toNat ≤ 32

/-- Whether a configuration fits can be decided. -/
instance (c : Config) : Decidable c.Fits := by unfold Config.Fits; infer_instance

/-- The registers of a machine of Corollary, read as those of the RP2040. -/
def read (s : SMState) : State :=
  { pc := s.pc, x := s.x, y := s.y, isr := s.isr, isrCount := s.isrCnt, osr := s.osr, osrCount := s.osrCnt
    tx := s.tx.data, rx := s.rx.data, delay := s.delay, latch := s.execPending, forced := s.hostExec
    irqWaiting := s.irqSetDone, pushWaiting := false, txStall := s.txStall, rxStall := s.rxStall }

/-- The shared registers of Corollary after the writes of one machine. -/
def Effect.apply (e : Effect) (sh : Corollary.Shared) : Corollary.Shared :=
  { pinsOut := put e.outMask e.outData sh.pinsOut, pinsDir := put e.dirMask e.dirData sh.pinsDir
    irq := sh.irq &&& ~~~e.irqClear ||| e.irqSet }

/-- With an empty mask nothing is taken from `d`. -/
@[simp] theorem put_zero (d r : BitVec 32) : put 0#32 d r = r := by
  rw [put, BitVec.not_zero, BitVec.and_allOnes, BitVec.and_zero, BitVec.or_zero]

/-- The empty effect changes nothing. -/
theorem apply_nothing (sh : Corollary.Shared) : Effect.apply {} sh = sh := by
  show (⟨put 0#32 _ _, put 0#32 _ _, sh.irq &&& ~~~0#8 ||| 0#8⟩ : Corollary.Shared) = sh
  rw [put_zero, put_zero, BitVec.not_zero, BitVec.and_allOnes, BitVec.or_zero]

/-! ## Bits -/

/-- In Corollary's mask for the low `n` bits, the bits below `n` are set and the others aren't. -/
theorem getLsbD_lowMask {n : Nat} (hn : n ≤ 32) (i : Nat) : (Corollary.lowMask n).getLsbD i = decide (i < n) := by
  simp only [Corollary.lowMask, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]
  exact decide_eq_decide.mpr (by omega)

/-- `low n v` has the lowest `n` bits of `v`, and zeros above them. -/
theorem getLsbD_low (n : Nat) (v : BitVec 32) (i : Nat) : (low n v).getLsbD i = (decide (i < 32) && (decide (i < n) && v.getLsbD i)) := by
  simp [low, BitVec.getLsbD_setWidth]

/-- Corollary takes the low `n` bits with a mask, and the specification with `low`. It's the
same. -/
theorem and_lowMask {n : Nat} (hn : n ≤ 32) (v : BitVec 32) : v &&& Corollary.lowMask n = low n v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, getLsbD_lowMask hn, getLsbD_low]
  simp [hi, Bool.and_comm]

/-- A bit count is at least 1. -/
theorem bits_pos (n : BitVec 5) : 1 ≤ bits n := by
  revert n; decide

/-- A bit count is at most 32. -/
theorem bits_le (n : BitVec 5) : bits n ≤ 32 := by
  revert n; decide

/-- Corollary's shift into the ISR, written with the operations that the specification uses. The new
bits come in at one end, and the old ones make room for them. -/
theorem shiftIn_eq (right : Bool) (isr v : BitVec 32) {n : Nat} (hn : n ≤ 32) : Corollary.shiftIn right isr n v =
    if right then isr >>> n ||| low n v <<< (32 - n) else isr <<< n ||| low n v := by
  cases right
  · simp [Corollary.shiftIn, and_lowMask hn]
  · simp only [Corollary.shiftIn, ite_true]
    congr 1
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_shiftLeft, getLsbD_low]
    by_cases h : i < 32 - n
    · simp [h]
    · simp [h, hi, show i - (32 - n) < 32 by omega, show i - (32 - n) < n by omega]

/-- Corollary's shift out of the OSR, in the words of the specification. -/
theorem shiftOut_eq (right : Bool) (osr : BitVec 32) {n : Nat} (hn : n ≤ 32) : Corollary.shiftOut right osr n =
    (if right then low n osr else osr >>> (32 - n), if right then osr >>> n else osr <<< n) := by
  cases right <;> simp [Corollary.shiftOut, and_lowMask hn]

/-- `extractLsb' 0 n` and `setWidth n` both give the low `n` bits of a word. -/
theorem extract_zero {n : Nat} (v : BitVec 32) : v.extractLsb' 0 n = v.setWidth n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

/-- The mask for the pins of `OUT`, for every value of OUT_COUNT. -/
theorem lowMask_out : ∀ n : BitVec 6, Corollary.lowMask (min n.toNat 32) = BitVec.ofNat 32 (2 ^ n.toNat - 1) := by decide

/-- The mask for at most five pins, which is what `SET` and the side-set can have. -/
theorem lowMask_five : ∀ n : Fin 6, Corollary.lowMask n.val = BitVec.ofNat 32 (2 ^ n.val - 1) := by decide

/-- `OUT PINS` writes the same on both. -/
theorem writeOut_eq (c : Config) (v r : BitVec 32) :
    Corollary.writeOutPins c.chip v r = put (pins c.outBase c.outCount.toNat) (onPins c.outBase v) r := by
  simp only [Corollary.writeOutPins, Corollary.writePins, Config.chip, put, pins, onPins, lowMask_out]

/-- `SET PINS` writes the same on both. -/
theorem writeSet_eq {c : Config} (h : c.Fits) (v r : BitVec 32) :
    Corollary.writeSetPins c.chip v r = put (pins c.setBase c.setCount.toNat) (onPins c.setBase v) r := by
  have h5 : c.setCount.toNat ≤ 5 := h.2.2.2.2.2.2.2.1
  have := lowMask_five ⟨c.setCount.toNat, by omega⟩
  simp only [Corollary.writeSetPins, Corollary.writePins, Config.chip, put, pins, onPins, Nat.min_eq_left h5]
  rw [this]

/-- An index means the same IRQ flag on both. -/
theorem flagOf_eq (id : Nat) (index : BitVec 5) : Corollary.irqIndex id index = flagOf id index := by
  have h : ∀ i : BitVec 5, (i.getLsbD 2).toNat = i.toNat % 8 / 4 := by decide
  simp only [Corollary.irqIndex, flagOf, h]
  split
  · omega
  · rfl

/-! ## Instructions -/

/-- An attempt at an instruction on Corollary, `r`, has come to the outcome that the RP2040's rules
give, from the same shared registers. -/
def Meets (r : Corollary.ExecResult) (sh : Corollary.Shared) : Outcome → Prop
  | .next s e => r.stalled = false ∧ r.jumpTo = none ∧ r.execNext = none ∧ read r.s = s ∧ r.sh = e.apply sh
  | .jump target s e => r.stalled = false ∧ r.jumpTo = some target ∧ r.execNext = none ∧ read r.s = s ∧ r.sh = e.apply sh
  | .exec w s e => r.stalled = false ∧ r.jumpTo = none ∧ r.execNext = some w ∧ read r.s = s ∧ r.sh = e.apply sh
  | .stall s e => r.stalled = true ∧ read r.s = s ∧ r.sh = e.apply sh

/-- A field of three bits has one of eight values. -/
theorem cases3 : ∀ f : BitVec 3, f = 0#3 ∨ f = 1#3 ∨ f = 2#3 ∨ f = 3#3 ∨ f = 4#3 ∨ f = 5#3 ∨ f = 6#3 ∨ f = 7#3 := by decide

/-- A field of two bits has one of four values. -/
theorem cases2 : ∀ f : BitVec 2, f = 0#2 ∨ f = 1#2 ∨ f = 2#2 ∨ f = 3#2 := by decide

section

variable (c : Config) (id : Nat) (env : SMEnv) (sh : Corollary.Shared) (s : SMState)

/-- `JMP` does the same on both. -/
theorem jmp_eq (f : BitVec 3) (g : BitVec 5) :
    Meets (Corollary.execJmp c.chip env sh s (.ofBits f) g) sh (jmp c ⟨env.pinsIn, sh.irq⟩ (read s) f.toNat g) := by
  have go : ∀ (t : SMState) (b : Bool), Meets { s := t, sh := sh, jumpTo := if b then some g else none } sh
      (if b then .jump g (read t) {} else .next (read t) {}) := by
    intro t b; cases b <;> exact ⟨rfl, rfl, rfl, rfl, (apply_nothing sh).symm⟩
  rcases cases3 f with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact go s true
  · exact go s (s.x == 0)
  · exact go { s with x := s.x - 1 } (s.x != 0)
  · exact go s (s.y == 0)
  · exact go { s with y := s.y - 1 } (s.y != 0)
  · exact go s (s.x != s.y)
  · have e : c.jmpPin.toNat % 32 = c.jmpPin.toNat := Nat.mod_eq_of_lt c.jmpPin.isLt
    have := go s (env.pinsIn.getLsbD (c.jmpPin.toNat % 32))
    rw [e] at this
    show Meets { s := s, sh := sh, jumpTo := if env.pinsIn.getLsbD (c.jmpPin.toNat % 32) then some g else none } sh _
    rw [e]
    exact this
  · exact go s (decide (s.osrCnt < bits c.pullThresh))

/-- `WAIT` does the same on both. -/
theorem wait_eq (pol : Bool) (f : BitVec 2) (g : BitVec 5) {o : Outcome}
    (h : wait c id ⟨env.pinsIn, sh.irq⟩ (read s) pol f.toNat g = some o) :
    Meets (Corollary.execWait c.chip id env sh s pol (.ofBits f) g) sh o := by
  have go : ∀ b : Bool, Meets { s := s, sh := sh, stalled := b != pol } sh (if b = pol then .next (read s) {} else .stall (read s) {}) := by
    intro b
    by_cases hb : b = pol
    · rw [ite_eq_left hb]; exact ⟨by simp [hb], rfl, rfl, rfl, (apply_nothing sh).symm⟩
    · rw [ite_eq_right hb]; exact ⟨by simpa using hb, rfl, (apply_nothing sh).symm⟩
  rcases cases2 f with rfl | rfl | rfl | rfl
  · have e : g.toNat % 32 = g.toNat := Nat.mod_eq_of_lt g.isLt
    simp only [wait, BitVec.reduceToNat, Option.some.injEq] at h
    subst h
    have := go (env.pinsIn.getLsbD (g.toNat % 32))
    rw [e] at this
    show Meets { s := s, sh := sh, stalled := env.pinsIn.getLsbD (g.toNat % 32) != pol } sh _
    rw [e]
    exact this
  · simp only [wait, BitVec.reduceToNat, Option.some.injEq] at h
    subst h
    exact go (env.pinsIn.getLsbD ((c.inBase.toNat + g.toNat) % 32))
  · simp only [wait, BitVec.reduceToNat, Option.some.injEq] at h
    subst h
    simp only [Corollary.execWait, Corollary.WaitSrc.ofBits, BitVec.reduceToNat, flagOf_eq]
    by_cases hp : sh.irq.getLsbD (flagOf id g) = pol
    · rw [ite_eq_right (by simp [hp]), ite_eq_left hp]
      cases pol
      · exact ⟨rfl, rfl, rfl, rfl, (apply_nothing sh).symm⟩
      · refine ⟨rfl, rfl, rfl, rfl, ?_⟩
        simp [Effect.apply, Corollary.clearFlag, flag]
    · rw [ite_eq_left (by simpa using hp), ite_eq_right hp]
      exact ⟨rfl, rfl, (apply_nothing sh).symm⟩
  · simp only [wait, BitVec.reduceToNat, reduceCtorEq] at h

/-- What a write of levels does to the registers that the machines share. -/
theorem apply_levels (base : BitVec 5) (count : Nat) (v : BitVec 32) :
    (levels base count v).apply sh = { sh with pinsOut := put (pins base count) (onPins base v) sh.pinsOut } := by
  show (⟨_, put 0#32 _ _, sh.irq &&& ~~~0#8 ||| 0#8⟩ : Corollary.Shared) = _
  rw [put_zero, BitVec.not_zero, BitVec.and_allOnes, BitVec.or_zero]
  rfl

/-- What a write of directions does to the registers that the machines share. -/
theorem apply_directions (base : BitVec 5) (count : Nat) (v : BitVec 32) :
    (directions base count v).apply sh = { sh with pinsDir := put (pins base count) (onPins base v) sh.pinsDir } := by
  show (⟨put 0#32 _ _, _, sh.irq &&& ~~~0#8 ||| 0#8⟩ : Corollary.Shared) = _
  rw [put_zero, BitVec.not_zero, BitVec.and_allOnes, BitVec.or_zero]
  rfl

/-- A FIFO of Corollary is full with four words. -/
theorem full_iff (l : Corollary.Fifo) : l.isFull = true ↔ ¬ l.data.length < 4 := by
  simp [Corollary.Fifo.isFull, Corollary.fifoDepth]

/-- The RX FIFO of the RP2040 has four places too, if it isn't joined. -/
theorem rxDepth_eq {c : Config} (h : c.Fits) : c.rxDepth = 4 := by simp [Config.rxDepth, h.2.2.1, h.2.2.2.1]

/-- The TX FIFO of the RP2040 has four places too, if it isn't joined. -/
theorem txDepth_eq {c : Config} (h : c.Fits) : c.txDepth = 4 := by simp [Config.txDepth, h.2.2.1, h.2.2.2.1]

/-- `IN` does the same on both, unless autopush finds the RX FIFO full. -/
theorem in_eq (hc : c.Fits) (f : BitVec 3) (g : BitVec 5) {o : Outcome}
    (h : (inSource c ⟨env.pinsIn, sh.irq⟩ (read s) f.toNat).map (shiftIn c (read s) (bits g)) = some o)
    (room : c.autopush = true → bits c.pushThresh ≤ min 32 (s.isrCnt + bits g) → s.rx.data.length < 4) :
    Meets (Corollary.execIn c.chip env sh s (.ofBits f) g) sh o := by
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
  have hv' : Corollary.inSource c.chip env s (.ofBits f) = v := by
    rcases cases3 f with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [inSource, BitVec.reduceToNat, Option.some.injEq, reduceCtorEq] at hv <;> exact hv
  have hi := shiftIn_eq c.inShiftdir s.isr v (bits_le g)
  have hb : Corollary.bitCount g = bits g := rfl
  have ht : Corollary.thresh c.chip.shift.pushThresh = bits c.pushThresh := rfl
  have hr : c.chip.shift.inShiftRight = c.inShiftdir := rfl
  have ha : c.chip.shift.autopush = c.autopush := rfl
  simp only [Corollary.execIn, shiftIn, hv', hb, ht, hr, ha, hi, rxDepth_eq hc]
  simp only [read, Bool.false_eq_true, ite_false]
  by_cases hp : c.autopush = true ∧ bits c.pushThresh ≤ min 32 (s.isrCnt + bits g)
  · have hl := room hp.1 hp.2
    rw [ite_eq_left hp, ite_eq_left hl, ite_eq_left (show c.autopush = true ∧ min 32 (s.isrCnt + bits g) ≥ bits c.pushThresh from hp),
      ite_eq_right (fun hf => (full_iff s.rx).mp hf hl)]
    exact ⟨rfl, rfl, rfl, rfl, (apply_nothing sh).symm⟩
  · rw [ite_eq_right hp, ite_eq_right (show ¬ (c.autopush = true ∧ min 32 (s.isrCnt + bits g) ≥ bits c.pushThresh) from hp)]
    exact ⟨rfl, rfl, rfl, rfl, (apply_nothing sh).symm⟩

/-- `OUT`, unless a word is in the TX FIFO while the OSR is shifted out to the threshold of
autopull. -/
theorem out_eq (f : BitVec 3) (g : BitVec 5) (idle : c.autopull = true → bits c.pullThresh ≤ s.osrCnt → s.tx.data = []) :
    Meets (Corollary.execOut c.chip sh s (.ofBits f) g) sh (out c (read s) f.toNat g) := by
  have hs := shiftOut_eq c.outShiftdir s.osr (bits_le g)
  by_cases hx : c.autopull = true ∧ bits c.pullThresh ≤ s.osrCnt
  · have h1 : Corollary.execOut c.chip sh s (.ofBits f) g = { s := { s with txStall := true }, sh := sh, stalled := true } := by
      unfold Corollary.execOut; exact ite_eq_left hx
    have h2 : out c (read s) f.toNat g = .stall { read s with txStall := true } {} := by
      have : ((read s).txStall || (read s).tx.isEmpty) = true := by
        rw [show (read s).tx = [] from idle hx.1 hx.2]; simp
      unfold out
      rw [ite_eq_left (show c.autopull = true ∧ bits c.pullThresh ≤ (read s).osrCount from hx), this]
    rw [h1, h2]
    exact ⟨rfl, rfl, (apply_nothing sh).symm⟩
  · have h1 : ∀ d, Corollary.execOut c.chip sh s d g =
        (let v := if c.outShiftdir then low (bits g) s.osr else s.osr >>> (32 - bits g)
         let osr := if c.outShiftdir then s.osr >>> bits g else s.osr <<< bits g
         let s : SMState := { s with osr, osrCnt := min 32 (s.osrCnt + bits g), crc := Corollary.crcFeed c.chip false (bits g) (v.getLsbD 0) s.crc }
         match d with
         | .pins => { s := s, sh := { sh with pinsOut := Corollary.writeOutPins c.chip v sh.pinsOut } }
         | .x => { s := { s with x := v }, sh := sh }
         | .y => { s := { s with y := v }, sh := sh }
         | .null => { s := s, sh := sh }
         | .pindirs => { s := s, sh := { sh with pinsDir := Corollary.writeOutPins c.chip v sh.pinsDir } }
         | .pc => { s := s, sh := sh, jumpTo := some (v.extractLsb' 0 5) }
         | .isr => { s := { s with isr := v, isrCnt := bits g }, sh := sh }
         | .exec => { s := s, sh := sh, execNext := some (v.extractLsb' 0 16) }) := by
      intro d
      unfold Corollary.execOut
      have hs' : Corollary.shiftOut c.chip.shift.outShiftRight s.osr (Corollary.bitCount g) = _ := hs
      rw [ite_eq_right (show ¬ (c.chip.shift.autopull = true ∧ s.osrCnt ≥ Corollary.thresh c.chip.shift.pullThresh) from hx), hs']
      rfl
    rw [h1]
    unfold out
    rw [ite_eq_right (show ¬ (c.autopull = true ∧ bits c.pullThresh ≤ (read s).osrCount) from hx)]
    rcases cases3 f with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, rfl, rfl, rfl, by rw [apply_levels]; simp only [writeOut_eq]; rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, (apply_nothing sh).symm⟩
    · exact ⟨rfl, rfl, rfl, rfl, (apply_nothing sh).symm⟩
    · exact ⟨rfl, rfl, rfl, rfl, (apply_nothing sh).symm⟩
    · exact ⟨rfl, rfl, rfl, rfl, by rw [apply_directions]; simp only [writeOut_eq]; rfl⟩
    · exact ⟨rfl, congrArg some (extract_zero _), rfl, rfl, (apply_nothing sh).symm⟩
    · exact ⟨rfl, rfl, rfl, rfl, (apply_nothing sh).symm⟩
    · exact ⟨rfl, rfl, congrArg some (extract_zero _), rfl, (apply_nothing sh).symm⟩

/-- `PUSH` does the same on both. -/
theorem push_eq (hc : c.Fits) (ifFull block : Bool) :
    Meets (Corollary.execPush c.chip sh s ifFull block) sh (push c (read s) ifFull block) := by
  unfold Corollary.execPush push
  rw [rxDepth_eq hc]
  by_cases h1 : ifFull = true ∧ s.isrCnt < bits c.pushThresh
  · rw [ite_eq_left (show ifFull = true ∧ s.isrCnt < Corollary.thresh c.chip.shift.pushThresh from h1),
      ite_eq_left (show ifFull = true ∧ (read s).isrCount < bits c.pushThresh from h1)]
    exact ⟨rfl, rfl, rfl, rfl, (apply_nothing sh).symm⟩
  rw [ite_eq_right (show ¬ (ifFull = true ∧ s.isrCnt < Corollary.thresh c.chip.shift.pushThresh) from h1),
    ite_eq_right (show ¬ (ifFull = true ∧ (read s).isrCount < bits c.pushThresh) from h1)]
  by_cases h2 : s.rx.data.length < 4
  · rw [ite_eq_right (fun hf => (full_iff s.rx).mp hf h2), ite_eq_left (show (read s).rx.length < 4 from h2)]
    exact ⟨rfl, rfl, rfl, rfl, (apply_nothing sh).symm⟩
  · rw [ite_eq_left ((full_iff s.rx).mpr h2), ite_eq_right (show ¬ (read s).rx.length < 4 from h2)]
    cases block
    · exact ⟨rfl, rfl, rfl, rfl, (apply_nothing sh).symm⟩
    · exact ⟨rfl, rfl, (apply_nothing sh).symm⟩

/-- `PULL` does the same on both. -/
theorem pull_eq (ifEmpty block : Bool) :
    Meets (Corollary.execPull c.chip sh s ifEmpty block) sh (pull c (read s) ifEmpty block) := by
  unfold Corollary.execPull pull
  by_cases h1 : (ifEmpty = true ∨ c.autopull = true) ∧ s.osrCnt < bits c.pullThresh
  · rw [ite_eq_left (show (ifEmpty = true ∨ c.chip.shift.autopull = true) ∧ s.osrCnt < Corollary.thresh c.chip.shift.pullThresh from h1),
      ite_eq_left (show (ifEmpty = true ∨ c.autopull = true) ∧ (read s).osrCount < bits c.pullThresh from h1)]
    exact ⟨rfl, rfl, rfl, rfl, (apply_nothing sh).symm⟩
  rw [ite_eq_right (show ¬ ((ifEmpty = true ∨ c.chip.shift.autopull = true) ∧ s.osrCnt < Corollary.thresh c.chip.shift.pullThresh) from h1),
    ite_eq_right (show ¬ ((ifEmpty = true ∨ c.autopull = true) ∧ (read s).osrCount < bits c.pullThresh) from h1)]
  obtain ⟨pc, x, y, isr, osr, isrCnt, osrCnt, delay, ep, he, sd, st, ⟨tx⟩, rx, dc, crc, f1, f2, f3, f4⟩ := s
  cases tx with
  | nil =>
      cases block
      · exact ⟨rfl, rfl, rfl, rfl, (apply_nothing sh).symm⟩
      · exact ⟨rfl, rfl, (apply_nothing sh).symm⟩
  | cons w tx => exact ⟨rfl, rfl, rfl, rfl, (apply_nothing sh).symm⟩

/-- `MOV` does the same on both. -/
theorem mov_eq (hc : c.Fits) (f : BitVec 3) (p : BitVec 2) (q : BitVec 3) {o : Outcome}
    (h : mov c ⟨env.pinsIn, sh.irq⟩ (read s) f.toNat p.toNat q.toNat = some o) :
    Meets (Corollary.execMov c.chip env sh s (.ofBits f) (.ofBits p) (.ofBits q)) sh o := by
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v', hv', h⟩ := Option.bind_eq_some_iff.mp h
  have e : Corollary.movApply (.ofBits p) (Corollary.movSource c.chip env s (.ofBits q)) = v' := by
    have e1 : Corollary.movSource c.chip env s (.ofBits q) = v := by
      rcases cases3 q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [movSource, BitVec.reduceToNat, Option.some.injEq, reduceCtorEq] at hv
      case inr.inr.inr.inr.inr.inl =>
        rw [← hv]
        have hn : (c.statusN.setWidth 3).toNat = c.statusN.toNat := by
          rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by have := hc.2.2.2.2.1; omega)
        show Corollary.statusValue c.chip s = _
        simp only [Corollary.statusValue, Config.chip, hn, Corollary.Fifo.level]
        rfl
      all_goals exact hv
    rw [e1]
    rcases cases2 p with rfl | rfl | rfl | rfl <;> simp only [movOperation, BitVec.reduceToNat, Option.some.injEq, reduceCtorEq] at hv' <;>
      exact hv'
  simp only [Corollary.execMov, e]
  rcases cases3 f with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [movTo, BitVec.reduceToNat, Option.some.injEq, reduceCtorEq] at h
  · subst h
    exact ⟨rfl, rfl, rfl, rfl, by rw [apply_levels, ← writeOut_eq]; rfl⟩
  · subst h; exact ⟨rfl, rfl, rfl, rfl, (apply_nothing sh).symm⟩
  · subst h; exact ⟨rfl, rfl, rfl, rfl, (apply_nothing sh).symm⟩
  · subst h; exact ⟨rfl, rfl, congrArg some (extract_zero _), rfl, (apply_nothing sh).symm⟩
  · subst h; exact ⟨rfl, congrArg some (extract_zero _), rfl, rfl, (apply_nothing sh).symm⟩
  · subst h; exact ⟨rfl, rfl, rfl, rfl, (apply_nothing sh).symm⟩
  · subst h; exact ⟨rfl, rfl, rfl, rfl, (apply_nothing sh).symm⟩

/-- `IRQ` does the same on both. -/
theorem irq_eq (clear wait : Bool) (g : BitVec 5) :
    Meets (Corollary.execIrq id sh s clear wait g) sh (irq id ⟨env.pinsIn, sh.irq⟩ (read s) clear wait g) := by
  have hset : ({ irqSet := flag (flagOf id g) } : Effect).apply sh = { sh with irq := Corollary.setFlag sh.irq (flagOf id g) } := by
    show (⟨put 0#32 _ _, put 0#32 _ _, sh.irq &&& ~~~0#8 ||| _⟩ : Corollary.Shared) = _
    rw [put_zero, put_zero, BitVec.not_zero, BitVec.and_allOnes]; rfl
  have hclr : ({ irqClear := flag (flagOf id g) } : Effect).apply sh = { sh with irq := Corollary.clearFlag sh.irq (flagOf id g) } := by
    show (⟨put 0#32 _ _, put 0#32 _ _, _ ||| 0#8⟩ : Corollary.Shared) = _
    rw [put_zero, put_zero, BitVec.or_zero]; rfl
  unfold Corollary.execIrq irq
  rw [flagOf_eq]
  cases clear
  · cases wait
    · exact ⟨rfl, rfl, rfl, rfl, hset.symm⟩
    · by_cases h1 : s.irqSetDone = true
      · by_cases h2 : sh.irq.getLsbD (flagOf id g) = true
        · simp only [h1, h2, read, Bool.false_eq_true, ite_false, ite_true, Bool.not_true]
          exact ⟨rfl, by simp [read, h1], (apply_nothing sh).symm⟩
        · simp only [h1, h2, read, Bool.false_eq_true, ite_false, ite_true, Bool.not_true]
          exact ⟨rfl, rfl, rfl, by simp [read, h1], (apply_nothing sh).symm⟩
      · simp only [h1, read, Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Bool.not_false]
        exact ⟨rfl, rfl, hset.symm⟩
  · exact ⟨rfl, rfl, rfl, rfl, hclr.symm⟩

/-- `SET` does the same on both. -/
theorem set_eq (hc : c.Fits) (f : BitVec 3) (g : BitVec 5) {o : Outcome} (h : set c (read s) f.toNat g = some o) :
    Meets (Corollary.execSet c.chip sh s (.ofBits f) g) sh o := by
  rcases cases3 f with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [set, BitVec.reduceToNat, Option.some.injEq, reduceCtorEq] at h
  · subst h; exact ⟨rfl, rfl, rfl, rfl, by rw [apply_levels, ← writeSet_eq hc]; rfl⟩
  · subst h; exact ⟨rfl, rfl, rfl, rfl, (apply_nothing sh).symm⟩
  · subst h; exact ⟨rfl, rfl, rfl, rfl, (apply_nothing sh).symm⟩
  · subst h; exact ⟨rfl, rfl, rfl, rfl, by rw [apply_directions, ← writeSet_eq hc]; rfl⟩

end

end Pio
