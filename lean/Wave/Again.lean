import Wave.Check

/-!
# Checking repeated frames

A drawing is one frame from reset. A host sends many, whenever it likes, and puts the next word into
the FIFO while the machine is still busy with the last one. When a frame is over, the program waits
at its `pull` for the next word, and the chip isn't quite as it was before the first frame: a
counter has run out, or a pin still has the last bit. So the next frame starts in another state,
which the evaluation of the first frame doesn't cover.

The way out is to leave those bits free as well. `homeL` has in its lanes all the states that are
like the loaded one except for some groups of register bits, where the bits of a group change
together. `Drawing.again` runs one frame from all of them and checks that it ends in such a state.
`Wave.Frames` is the theorem about it.

That's for programs that wait for the host. `hears` is the check for those that wait for the world
outside.
-/

namespace Wave

open Corollary Corollary.Lanes Corollary.Proofs

/-- The instruction does not ask how many words there are, does not go on without the word it wants,
and runs no data as an instruction. -/
def plain : Op → Bool
  | .pull _ block _ => block
  | .mov dst _ src => decide (dst ≠ .exec) && decide (src ≠ .status)
  | .out dst _ => decide (dst ≠ .exec)
  | _ => true

/-- The instruction is `pull block`, without a condition. -/
def isPull : Op → Bool
  | .pull false true _ => true
  | _ => false

/-- The registers in which two frames may differ: X, Y, ISR and CRC of the machine, and the levels
and directions of the pins. -/
def regAt (s : SMState) (sh : Shared) : Nat → Word
  | 0 => s.x
  | 1 => s.y
  | 2 => s.isr
  | 3 => s.crc
  | 4 => sh.pinsOut
  | _ => sh.pinsDir

/-- Place `q` is bit `q % 32` of register `q / 32`. -/
def bitAt (s : SMState) (sh : Shared) (q : Nat) : Bool := (regAt s sh (q / 32)).getLsbD (q % 32)

/-- Bit `i` of register `k` in the family. It's free if its place is in one of the groups `G`, and
as in the loaded machine otherwise. The bit for group `j` has the number `P + j`, and where it's 0
the group is as in the loaded machine. -/
def homeLevel (G : List (List Nat)) (P : Nat) (s : SMState) (sh : Shared) (k i : Nat) : Level :=
  match G.findIdx? (·.contains (32 * k + i)) with
  | some j => .bit (P + j) (bitAt s sh (32 * k + i))
  | none => .const (bitAt s sh (32 * k + i))

/-- The whole family in lanes, with every level in the synchronizer: the bits from `P + G.length` on
are for these. -/
def homeL (u : Nat) (F : ChipState) (m : Fin 3) (G : List (List Nat)) (P : Nat) : Chip :=
  let c := Chip.of u F
  let r := fun k => spread u 32 (homeLevel G P (F.sm m) F.shared k)
  { c.put m { c.mach m with x := r 0, y := r 1, isr := r 2, crc := r 3 } { c.sh with out := r 4, dir := r 5 } with
    sync1 := spread u 20 fun i => .bit (P + G.length + i) false
    sync2 := spread u 20 fun i => .bit (P + G.length + 20 + i) false }

/-- The registers of `regAt`, packed for all lanes. -/
def regL (a : Mach) (p : Pins) : Nat → Nat
  | 0 => a.x
  | 1 => a.y
  | 2 => a.isr
  | 3 => a.crc
  | 4 => p.out
  | _ => p.dir

/-- The lanes are in the family: machine `m` is back at its instruction, the bits outside the groups
are those of `F` in every lane, and the bits of a group have changed together. -/
def homeOK (u : Nat) (F : ChipState) (m : Fin 3) (G : List (List Nat)) (c : Chip) : Bool :=
  let a := c.mach m
  let b := F.sm m
  let bits := fun q => regL a c.sh (q / 32) >>> (q % 32)
  decide (a.pc = b.pc ∧ a.isrCnt = b.isrCnt ∧ a.delay = b.delay ∧ a.execPending = b.execPending ∧ a.hostExec = b.hostExec ∧
    a.irqSetDone = b.irqSetDone ∧ a.divCount = b.divCount ∧ c.sh.irq = F.shared.irq) &&
  (List.range 6).all fun k => (List.range 32).all fun i =>
    match G.findIdx? (·.contains (32 * k + i)) with
    | none => decide (sameFlag u (bits (32 * k + i)) = some (bitAt b F.shared (32 * k + i)))
    | some j =>
        let r := (G.getD j []).headD 0
        decide (sameFlag u (bits (32 * k + i) ^^^ bits r) = some (bitAt b F.shared (32 * k + i) ^^ bitAt b F.shared r))

/-- Machine `m` of the chip `F` is alone, all that its program does is `plain`, no instruction of
the host is waiting, and its FIFOs are empty. -/
def listens (F : ChipState) (m : Fin 3) : Bool :=
  let s := F.sm m
  decide (F.sms.size = 3 ∧ F.enabled.getLsbD m = true ∧ (F.cfg m).shift.autopull = false ∧ s.execPending = none ∧ s.hostExec = false ∧
    s.tx.data = [] ∧ s.rx.data = []) &&
  ((List.finRange 3).all fun i => decide (i = m) || !((F.sm i).hostExec || F.enabled.getLsbD i)) &&
  (List.range 32).all fun p => plain (decode (F.imemFn (BitVec.ofNat 5 p))).op

/-- A machine that `listens` stands at a `pull`, in a clock in which it executes, and the `pull`
changes no pin on the way, whatever the bits of the groups `G` are. `P` is the number of payload
bits. -/
def waits (F : ChipState) (m : Fin 3) (G : List (List Nat)) (P : Nat) : Bool :=
  let cfg := F.cfg m
  let s := F.sm m
  listens F m && decide (s.delay = 0 ∧ s.divCount = 0 ∧ 0 < cfg.div) && isPull (decode (F.imemFn s.pc)).op &&
  force (everyLane (P + G.length + 40 + 1)) fun u =>
    let p := (homeL u F m G P).sh
    decide (Lanes.applySideSet u cfg (splitDs cfg (decode (F.imemFn s.pc)).ds) p = p)

/-- The outputs of the lanes `c` are what `d` wants in every column that goes on after clock `T`. -/
def Drawing.staysAt (d : Drawing) (u : Nat) (F : ChipState) (T : Nat) (c : Chip) : Bool :=
  force (c.outs u F) fun X => (List.range d.width).all fun k => decide (d.start (fun _ => 0) (k + 1) ≤ T) ||
    normList Level.norm (d.demandsAt k) fun D => decide ((X ^^^ spread u 23 (look D)) &&& rep u (maskOf D) = 0)

/-- **The check for frame after frame.** Machine `m` of the chip `F` waits at a `pull`, and `G` are
the groups of register bits in which it may differ from `F` when it waits there again. The check
says that from all these states and for every payload, the word `f` gives the first `T` clocks of
`d`, the words `rx` come in, and then the machine is back at its `pull`, with the pins at the levels
of `d` for the clocks that are left of it. -/
def Drawing.again (d : Drawing) (P : Nat) (F : ChipState) (m : Fin 3) (G : List (List Nat)) (T : Nat) (f : Nat → Level) (rx : List (Nat → Level)) : Bool :=
  waits F m G P && decide (0 < d.width ∧ 0 < d.unit ∧ 0 < T ∧ T ≤ d.clocks fun _ => 0) && d.possible && ((List.range d.width).all fun c => d.okAt P c) &&
  allBelow P f && rx.all (allBelow P) &&
  force (d.bitsFrom (P + G.length + 40) (upTo T (d.segments fun _ => 0))) fun K => force (everyLane (K + 1)) fun u => forceSpine (program F) fun prog =>
  match runMarked u F prog (join ((d.rowsFast u (P + G.length + 40) (upTo T (d.segments fun _ => 0))).map fun x => (x.1, false, x.2)))
      [(homeL u F m G P).act (some (.push m (spread u 32 f)))] with
  | none => false
  | some cs => cs.all fun c => homeOK u F m G c && d.staysAt u F T c &&
      decide ((c.mach m).tx = [] ∧ (c.mach m).rx = rx.map (spread u 32) ∧ (c.mach m).txStall = false ∧ (c.mach m).rxStall = false)

/-! ## When the world outside decides

A receiver waits for its wire, and a device that follows the clock of another chip waits for that.
There it is the world outside that decides what comes next and when. Here are several drawings of
what may come, each with the words that the program takes for it and those that come in, and one
evaluation for each drawing. `Wave.Listen` is the theorem about all their sequences. -/

/-- A drawing with the words that have to be there when it begins, and those that have come in when
it is over, as functions of the payload. -/
structure Piece where
  d : Drawing
  tx : List (Nat → Level) := []
  rx : List (Nat → Level) := []

/-- Pin `i` in the synchronizer: free on the pins `N`, with the number `k + i`, and as in `s` on the
others. -/
def syncLevel (N : List Nat) (s : BitVec 20) (k i : Nat) : Level := if i ∈ N then .bit (k + i) false else .const (s.getLsbD i)

/-- Where a program can stand between two drawings: the instruction, the phase of the clock divider,
and the levels in the synchronizer. -/
structure Stop where
  pc : BitVec 5
  phase : Nat
  sync1 : BitVec 20
  sync2 : BitVec 20
  deriving DecidableEq

/-- Where the program stands at the start. -/
def atStart (F : ChipState) (m : Fin 3) : Stop := ⟨(F.sm m).pc, (F.sm m).divCount, F.sync1, F.sync2⟩

/-- The family of `homeL` at the place `q`, with any levels of the pins `N` in the synchronizer. -/
def restL (u : Nat) (F : ChipState) (m : Fin 3) (G : List (List Nat)) (N : List Nat) (P : Nat) (q : Stop) : Chip :=
  let c := homeL u F m G P
  { c.put m { c.mach m with pc := q.pc, divCount := q.phase } c.sh with
    sync1 := spread u 20 (syncLevel N q.sync1 (P + G.length))
    sync2 := spread u 20 (syncLevel N q.sync2 (P + G.length + 20)) }

/-- The lanes are in the family of `restL`, at one of the places `D`. The OSR has to be as in `F`,
unless it does not matter (`free`). -/
def restOK (u : Nat) (F : ChipState) (m : Fin 3) (G : List (List Nat)) (N : List Nat) (D : List Stop) (free : Bool) (c : Chip) : Bool :=
  let a := c.mach m
  let b := F.sm m
  homeOK u F m G (c.put m { a with pc := b.pc, divCount := b.divCount } c.sh) &&
  decide (free = true ∨ a.osr = rep u b.osr ∧ a.osrCnt = b.osrCnt) &&
  D.any fun q => decide (a.pc = q.pc ∧ a.divCount = q.phase) && (List.range 20).all fun i => decide (i ∈ N) ||
    decide (sameFlag u (c.sync1 >>> i) = some (q.sync1.getLsbD i) ∧ sameFlag u (c.sync2 >>> i) = some (q.sync2.getLsbD i))

/-- **The check for one drawing of many.** `F` is the chip as it was loaded. From every state that
is like it but for the groups `G` of register bits, the pins `N` in the synchronizer and the place
of the program, one of `D`, with the words of the piece in the TX FIFO, and for every payload, every
input and every length of the breaks, the chip shows the drawing, takes its words, has the words
that have to come in, and is in such a state again. -/
def Piece.check (x : Piece) (P : Nat) (F : ChipState) (m : Fin 3) (G : List (List Nat)) (N : List Nat) (D : List Stop) (free : Bool) : Bool :=
  decide (0 < x.d.width ∧ 0 < x.d.unit ∧ x.tx.length ≤ fifoDepth) && ((List.range x.d.width).all fun c => x.d.okAt P c) &&
  x.tx.all (allBelow P) && x.rx.all (allBelow P) &&
  force (x.d.bitsFrom (P + G.length + 40) (x.d.segments fun _ => 0)) fun K => force (everyLane (K + 1)) fun u => forceSpine (program F) fun prog =>
  match runMarked u F prog (join (x.d.markedFast u (P + G.length + 40) (List.range x.d.width)))
      (D.map fun q => x.tx.foldl (fun c f => c.act (some (.push m (spread u 32 f)))) (restL u F m G N P q)) with
  | none => false
  | some cs => cs.all fun c => restOK u F m G N D free c &&
      decide ((c.mach m).tx = [] ∧ (c.mach m).rx = x.rx.map (spread u 32) ∧ (c.mach m).txStall = false ∧ (c.mach m).rxStall = false)

/-- Every piece begins at a `pull` that finds a word. Then what is in the OSR does not matter. -/
def pulls (P : Nat) (F : ChipState) (m : Fin 3) (G : List (List Nat)) (D : List Stop) (l : List Piece) : Bool :=
  waits F m G P && (D.all fun q => decide (q.pc = (F.sm m).pc ∧ q.phase = 0)) && l.all fun x => decide (x.tx ≠ [])

/-- **The check for one drawing after the other**, in any order: machine `m` of the chip `F` is
alone, and every piece of `l` passes, from the start and from the places `D`. -/
def hears (P : Nat) (F : ChipState) (m : Fin 3) (G : List (List Nat)) (N : List Nat) (D : List Stop) (l : List Piece) : Bool :=
  let D := atStart F m :: D
  let all := fun free => l.all fun x => x.check P F m G N D free
  listens F m && bif pulls P F m G D l then all true else all false

-- only the kernel evaluates a check, and the elaborator must not try to
attribute [irreducible] Drawing.again Piece.check

end Wave
