import Corollary.Scenario

/-!
# Generating random scenarios

Real programs are polite. These aren't: a random number generator with a fixed seed fills the
program memory with arbitrary words, gives every machine arbitrary settings and an arbitrary start
address, and then disturbs the chip with pushes, executed instructions, pops and changing pins.
Whatever the machines do then, the Verilog has to do the same thing in the same clock.

The six seeds here are committed. `corollary fuzz` (`Main.lean`) makes as many more as you like.
-/

namespace Corollary

/-- A small random number generator. The same seed gives the same numbers on every machine. -/
structure Rng where
  /-- The state of the generator, one 64-bit number. -/
  s : UInt64

/-- The next 31 random bits. -/
def Rng.next (r : Rng) : Rng × Nat :=
  let s := r.s * 6364136223846793005 + 1442695040888963407
  ({ s }, (s >>> 33).toNat)

/-- A value in `[0, n)`, close to uniform. -/
def Rng.below (r : Rng) (n : Nat) : Rng × Nat :=
  let (r, v) := r.next
  (r, v % n)

/-- The random scenario of a seed. -/
def scFuzz (seed : Nat) : Scenario := Id.run do
  let mut rng : Rng := { s := UInt64.ofNat (seed * 7919 + 17) }
  let mut ops : List (Nat × HostOp) := []
  let mut t := 400
  -- the program: three words in four are instructions that keep running and touch pins, and one in
  -- four is any word at all (reserved fields, waits that block, `exec`, everything)
  for a in [0:32] do
    let (r1, raw) := rng.below 65536
    let (r2, pick) := r1.below 4
    let (r3, kind) := r2.below 9
    let (r4, f) := r3.below 256
    let (r5, dsv) := r4.below 32
    rng := r5
    let ds := BitVec.ofNat 5 dsv
    let biased : Op :=
      match kind with
      | 0 => .jmp (JmpCond.ofBits (BitVec.ofNat 3 (f / 32))) (BitVec.ofNat 5 (f % 32))
      | 1 => .in_ (InSrc.ofBits (BitVec.ofNat 3 (f / 32))) (BitVec.ofNat 5 (f % 32))
      | 2 => .out (OutDst.ofBits (BitVec.ofNat 3 (f / 32 % 7))) (BitVec.ofNat 5 (f % 32))
      | 3 => .mov (MovDst.ofBits (BitVec.ofNat 3 (f / 32))) (MovOp.ofBits (BitVec.ofNat 2 (f / 8 % 4)))
               (MovSrc.ofBits (BitVec.ofNat 3 (f % 8)))
      | 4 => .set (SetDst.ofBits (BitVec.ofNat 3 (f / 32 % 5))) (BitVec.ofNat 5 (f % 32))
      | 5 => .push (f % 2 = 1) false 0
      | 6 => .pull (f % 2 = 1) false 0
      | 7 => .irq false (f % 2 = 1) false (BitVec.ofNat 5 (f / 2 % 32))
      | _ => .set .pins (BitVec.ofNat 5 (f % 32))
    let w := if pick = 0 then raw else (encode { ds, op := biased }).toNat
    ops := ops ++ [(t, .write (Reg.imem a) (BitVec.ofNat 32 w))]
    t := t + writeGap
  -- the machines' settings
  for i in [0:numSM] do
    let (r1, div) := rng.below 4
    let (r2, wb) := r1.below 32
    let (r3, wt) := r2.below 32
    let (r4, jp) := r3.below 20
    let (r5, bits) := r4.below 256
    let (r6, sh) := r5.below 131072
    let (r7, pin) := r6.below 4294967296
    let (r8, pc) := r7.below 32
    let (r9, poly) := r8.below 4294967296
    rng := r9
    let exec : ExecCtrl :=
      { wrapBottom := BitVec.ofNat 5 (min wb wt), wrapTop := BitVec.ofNat 5 (max wb wt),
        jmpPin := BitVec.ofNat 5 jp, sideEn := bits % 2 = 1, sidePindir := bits / 2 % 2 = 1,
        statusSel := bits / 4 % 2 = 1, statusN := BitVec.ofNat 3 (bits / 8) }
    let shift := ShiftCtrl.ofWord (BitVec.ofNat 32 sh)
    -- pin groups mostly on the eight pins that go both ways, so that writes can be seen
    let pins : PinCtrl :=
      { outBase := BitVec.ofNat 5 (pin % 8), setBase := BitVec.ofNat 5 (pin / 8 % 8),
        sidesetBase := BitVec.ofNat 5 (pin / 64 % 8), inBase := BitVec.ofNat 5 (pin / 512 % 20),
        outCount := BitVec.ofNat 6 (1 + pin / 16384 % 8), setCount := BitVec.ofNat 3 (1 + pin / 131072 % 5),
        sidesetCount := BitVec.ofNat 3 (pin / 1048576 % 3) }
    -- the part that repeats has at least four instructions if possible
    let exec := { exec with wrapTop := BitVec.ofNat 5 (max (max wb wt) (min 31 (min wb wt + 3))) }
    ops := ops ++
      [ (t, .write (Reg.smClkdiv i) (BitVec.ofNat 32 (div + 1)))
      , (t + writeGap, .write (Reg.smExecCtrl i) exec.toWord)
      , (t + 2 * writeGap, .write (Reg.smShiftCtrl i) shift.toWord)
      , (t + 3 * writeGap, .write (Reg.smPinCtrl i) pins.toWord)
      , (t + 4 * writeGap, .write (Reg.smAddr i) (BitVec.ofNat 32 pc))
      , (t + 5 * writeGap, .write (Reg.smCrcPoly i) (BitVec.ofNat 32 poly)) ]
    t := t + 6 * writeGap
  let (r1, oeInv) := rng.below 256
  let (r2, outInv) := r1.below 32768
  let (r3, inInv) := r2.below 1048576
  rng := r3
  ops := ops ++ [ (t, .write Reg.gpioOeInv (BitVec.ofNat 32 oeInv)),
                  (t + writeGap, .write Reg.gpioOutInv (BitVec.ofNat 32 outInv)),
                  (t + 2 * writeGap, .write Reg.gpioInInv (BitVec.ofNat 32 inInv)) ]
  t := t + 3 * writeGap
  -- one word for each TX FIFO, then everything is turned on
  for i in [0:numSM] do
    let (r1, v) := rng.below 4294967296
    rng := r1
    ops := ops ++ [(t, .write (Reg.txf i) (BitVec.ofNat 32 v))]
    t := t + writeGap
  ops := ops ++ [enableOp ((1 <<< numSM) - 1) t]
  t := t + writeGap
  -- while it runs: random pushes, executed instructions, pops and reads
  let mut stim : List (Nat × BitVec 20) := [(0, BitVec.allOnes 20)]
  let runStart := t
  for _ in [0:12] do
    let (r1, kind) := rng.below 8
    let (r2, i) := r1.below numSM
    let (r3, v) := r2.below 4294967296
    rng := r3
    match kind with
    | 0 => ops := ops ++ [(t, .write (Reg.txf i) (BitVec.ofNat 32 v))]; t := t + writeGap
    | 1 => ops := ops ++ [(t, .write (Reg.smInstr i) (BitVec.ofNat 32 (v % 65536)))]; t := t + writeGap
    | 2 => ops := ops ++ [(t, .read (Reg.rxf i))]; t := t + hostGap
    | 3 => ops := ops ++ [(t, .write Reg.irqForce (BitVec.ofNat 32 (v % 256)))]; t := t + writeGap
    | 4 => ops := ops ++ [(t, .read Reg.fstat)]; t := t + hostGap
    | 5 => ops := ops ++ [(t, .read (Reg.smCrc i))]; t := t + hostGap
    | 6 => ops := ops ++ [(t, .write (Reg.smCrc i) (BitVec.ofNat 32 v))]; t := t + writeGap
    | _ => ops := ops ++ [(t, .write Reg.ctrl (BitVec.ofNat 32 (15 + 16 * (v % 16))))]; t := t + writeGap
  -- meanwhile the pads change every few dozen clocks
  let mut c := runStart
  while c < t do
    let (r1, v) := rng.below 1048576
    let (r2, d) := r1.below 60
    rng := r2
    stim := stim ++ [(c, BitVec.ofNat 20 v)]
    c := c + 5 + d
  ops := ops ++ [(t, .read Reg.irq), (t + hostGap, .read Reg.flevel)]
  { name := s!"fuzz{seed}", cycles := t + 2 * hostGap + 10, host := ops, env := .stimulus stim }

/-- The six random scenarios that `corollary emit` writes. -/
def fuzzScenarios : List Scenario := (List.range 6).map fun i => scFuzz (i + 1)

end Corollary
