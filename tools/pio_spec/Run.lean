import Pio.Programs

/-!
Run `Pio.Block.clock` for `check.py`: `lake env lean --run ../tools/pio_spec/Run.lean IN OUT CLOCKS`.

Every line of IN is one program for state machine 0, as numbers: the 21 fields of its configuration, the number of words and the words, the number of FIFO
words and the words, then for each clock the levels on GPIO 0 to 7.  The machine starts at address 0 with those FIFO words, and GPIO 8 to 14
are outputs that it can read back, without a delay.  These are the levels at the machine: the registers on the way in (`Pio.Inlet`) are not run here.  OUT gets
a line for every clock: the levels of GPIO 8 to 14, X, Y, ISR, OSR, the number of words in the RX FIFO,
the program counter and the delay at the start of the clock, and after the last clock the words in the RX FIFO.

With `--scope IN OUT` it runs nothing.  OUT gets a line for every program: does the datasheet give all its words a meaning (`Pio.defined`), does one of
them run data as an instruction (`Pio.runsData`), does one wait for an IRQ flag or clear one (`Pio.usesFlags`), does one look at a pin
(`Pio.looksAtPins`), and the registers CLKDIV, EXECCTRL, SHIFTCTRL and PINCTRL of the chip for this configuration (`Pio.Config.chip`).  These are the definitions in `Pio.every_on_pins` and `Pio.plain_steady`.
-/

open Pio

def config (f : Nat → Nat) : Config where
  clkdivInt := .ofNat 16 (f 0)
  sideEn := f 1 != 0
  sidePindir := f 2 != 0
  jmpPin := .ofNat 5 (f 3)
  wrapTop := .ofNat 5 (f 4)
  wrapBottom := .ofNat 5 (f 5)
  statusSel := f 6 != 0
  statusN := .ofNat 4 (f 7)
  pullThresh := .ofNat 5 (f 8)
  pushThresh := .ofNat 5 (f 9)
  outShiftdir := f 10 != 0
  inShiftdir := f 11 != 0
  autopull := f 12 != 0
  autopush := f 13 != 0
  sidesetCount := .ofNat 3 (f 14)
  setCount := .ofNat 3 (f 15)
  outCount := .ofNat 6 (f 16)
  inBase := .ofNat 5 (f 17)
  sidesetBase := .ofNat 5 (f 18)
  setBase := .ofNat 5 (f 19)
  outBase := .ofNat 5 (f 20)

/-- The lines of the file: the configuration, the words of the program, and the numbers after them. -/
def programs (input : String) : IO (Array (Config × Array Nat × Array Nat)) := do
  (← IO.FS.lines input).mapM fun line => do
    let v := (line.splitOn " ").toArray.map String.toNat!
    let n := v[21]!
    return (config (v[·]!), v.extract 22 (22 + n), v.extract (22 + n) v.size)

def main (args : List String) : IO Unit := do
  match args with
  | ["--scope", input, output] =>
    let out ← IO.FS.Handle.mk output .write
    for (c, words, _) in ← programs input do
      let words := words.map (BitVec.ofNat 16)
      let k := c.chip
      out.putStrLn s!"{words.all defined} {words.any runsData} {words.any usesFlags} {words.any looksAtPins} {(Corollary.clkdivToWord k.clkdiv).toNat} {
        k.exec.toWord.toNat} {k.shift.toWord.toNat} {k.pins.toWord.toNat}"
  | [input, output, clocks] =>
    let out ← IO.FS.Handle.mk output .write
    for (c, words, v) in ← programs input do
      let k := v[0]!
      let tx := v.extract 1 (1 + k)
      let pads := v.extract (1 + k) v.size
      let mem (a : BitVec 5) : BitVec 16 := .ofNat 16 (words.getD a.toNat 0)
      let mut b : Block := { m0 := { s := { tx := tx.toList.map (BitVec.ofNat 32) } }, dir := 0x7F00 }
      for t in [0:clocks.toNat!] do
        let s := b.m0.s
        out.putStrLn s!"{(b.out.extractLsb' 8 7).toNat} {s.x.toNat} {s.y.toNat} {s.isr.toNat} {s.osr.toNat} {s.rx.length} {s.pc.toNat} {s.delay}"
        match b.clock (fun _ => c) mem (· == 0) (BitVec.ofNat 32 pads[t]! ||| (b.out &&& 0x7F00)) none with
        | some b' => b := b'
        | none => throw (.userError s!"the datasheet does not say what happens in clock {t}: {words}")
      out.putStrLn (" ".intercalate ("rx" :: b.m0.s.rx.map (toString ·.toNat)))
  | _ => throw (.userError "IN OUT CLOCKS, or --scope IN OUT")
