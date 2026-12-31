import Wave.Synth
import Wave.Frames
import Wave.Page
import Wave.Drift
import Corollary.Programs.Emitted
import Corollary.Scenario

/-!
# `draw` turns a waveform into a program and a proof

Run `lake exe draw prove <file>` on a drawing in the format in `tools/draw/README.md`. The search
returns a program and host settings in JSON. The generated Lean file checks the RTL netlists against
the drawing for every payload and compatible input.

The Lean file doesn't say what the picture is. It includes the picture file itself, as text, and the
theorem is about what the parser in `Wave/Page.lean` reads in this text.

The file also has a theorem about any number of frames, if there is one. Either any number of words,
each with a payload, give the picture again and again, whenever they come once the machine is on
(`round` looks for what this needs), or the picture may come again and again on the wires
(`listening`). In the first case not every frame is the whole picture. The session can end when the
program looks for its next word, and the next frame can begin then, if its word is there. Both may
be before the picture is over, and the file says how many of its clocks there are at least. What the
next frame cuts off are only clocks in which the outputs are at rest (`Piece.Repeats`).

These are the other commands:

* `draw eye <file>` finds the program as `prove` does. Then it opens every input clock that the
  program doesn't look at, so the theorem says exactly when it looks.
* `draw check <file> <image>` does the same for a program that is there already. An image is the
  name of a shipped program or a JSON file, for example one that `tools/pio2corollary.py` made from
  a `.pio` file.
* `draw show <image>` prints the picture of a program. It runs the program on a word whose bits are
  letters.
* `draw hear <file> <image>` is for a file with several pictures. Its theorem is about every
  sequence of them, so the program may do something else in each.
* `draw listen <file>` looks for a program that only listens to what the picture shows.
* `draw link <file>` looks for a program at each end of the wires. Its theorem is about two chips,
  and if the listener needs only one edge to find its place there is a second one, for two clocks
  that aren't the same.
* `draw play <file>` lets the host send every level of the picture, and the program only keeps the
  time. `prove` does this when it finds nothing better.

Nothing in this file has to be trusted. Lean checks the theorem, from the picture file and from the
program in the file that is written. If a command changes the picture (`eye`, `listen`, and `link`
for a line that is open in the first column), it writes the new one as a picture file of its own,
and the theorem is about that one.
-/

open Corollary Corollary.Asm Corollary.Programs Corollary.Lanes Corollary.Proofs Wave

namespace Draw

/-! ## The picture as a file -/

/-- The words of a line. -/
def fields (s : String) : List String := ((s.map fun c => if c.isWhitespace then ' ' else c).splitOn " ").filter (· ≠ "")

/-- A picture for the tool, with the names of its lines. -/
structure Input where
  name : String
  unit : Nat
  lines : List (Side × Nat × String)
  names : List String
  /-- clocks before the first cell, if the file says so -/
  lead : Option Nat := none
  /-- the words for the TX FIFO and those in the RX FIFO at the end, if the file has them -/
  send : List String := []
  get : List String := []

/-- The picture as a drawing whose first cell lasts `lead` clocks longer. -/
def Input.drawing (x : Input) (lead : Nat) : Drawing := .ofText x.unit lead x.lines

/-- The picture has a break. -/
def Input.breaks (x : Input) : Bool := !(x.drawing 1).breaks.isEmpty

/-- A page as Lean reads it, for the tool. -/
def Input.ofPage (name : String) (p : Page) : Input :=
  { name, unit := p.unit, lines := p.rows.map fun r => (r.side, r.pin, .ofList r.cells), names := p.rows.map fun r => .ofList r.name
    lead := p.lead, send := p.send.map .ofList, get := p.get.map .ofList }

/-- The picture as a page, the way back from `Input.ofPage`. `name` is what stands behind `picture`
in a file with several. -/
def Input.page (x : Input) (name : String := "") : Page :=
  { name := name.toList, unit := x.unit, lead := x.lead, send := x.send.map (·.toList), get := x.get.map (·.toList)
    rows := (x.lines.zip x.names).map fun ((side, pin, cells), name) => ⟨side, pin, name.toList, cells.toList⟩ }

/-- The payload bits of the picture and of its words. -/
def payload (x : Input) : Nat :=
  ((x.lines.map (·.2.2) ++ x.send ++ x.get).flatMap fun s => s.toList.map fun c => match Cell.ofChar c with
    | .bit i _ => i + 1
    | _ => 0).foldl max 0

/-! ## Running it -/

/-- What an output does in one clock, over all payloads: a constant, a bit, or a mixture of bits. -/
def cellChar (n : Nat) (value drive : Nat → Bool) : Char := Id.run do
  let sym := fun (f : Nat → Bool) => (List.range n).filter fun i => f (i + 1) != f 0
  match sym drive with
  | [] =>
      if !drive 0 then return '.'
      match sym value with
      | [] => return if value 0 then '-' else '_'
      | [i] => return Synth.letter i (value 0)
      | _ => return '*'
  -- an open drain line lets go for one level of the bit
  | [i] => return if (sym value).isEmpty && !value 0 then Synth.letter i (!drive 0) else '*'
  | _ => return '*'

/-- The outputs of one clock as a drawing. -/
def outChar (n X pin : Nat) : Char :=
  cellChar n (fun a => X.testBit (64 * a + pin)) fun a => pin ≥ 8 || X.testBit (64 * a + 15 + pin)

/-- Where a run leaves the drawing. -/
structure Trouble where
  column : Nat
  text : String
  /-- the outputs so far with their column: clock by clock, or change by change if the cells are
  long -/
  seen : Array (Nat × Nat)

/-- Run the program along the rows of the drawing, as `Drawing.check` does, and say where it goes
wrong. -/
def follow (d : Drawing) (P : Nat) (F : ChipState) (tx : List (Fin 3 × (Nat → Level))) (rx : List (Fin 3 × List (Nat → Level))) :
    Except Trouble Unit := do
  let K := d.bitsFrom P (d.segments fun _ => 0)
  let u := everyLane (K + 1)
  let prog := program F
  let clock := fun (col : Nat) (r : Row) (c : Chip) (seen : Array (Nat × Nat)) => show Except Trouble _ from
    match c.advance u F prog r.ext with
    | none => throw ⟨col, "what the program does next depends on the payload or on a free input", seen⟩
    | some (X, c') =>
        let seen := if d.unit ≤ 40 || seen.back? != some (col, X) then seen.push (col, X) else seen
        let bad := (X ^^^ r.want) &&& rep u r.mask
        if bad ≠ 0 then
          let i := ((List.range 23).find? fun i => (List.range (K + 1)).any fun a => bad.testBit (64 * a + i)).getD 0
          -- a lane is the run for one payload: every bit 0, or only one bit 1
          let a := ((List.range (K + 1)).find? fun a => bad.testBit (64 * a + i)).getD 0
          let pin := if i < 15 then i else i - 15
          let what := if pin < 8 && !X.testBit (64 * a + 15 + pin) then "let go" else if X.testBit (64 * a + pin) then "high" else "low"
          let who := if K = 0 then "" else if a = 0 then ", when every bit is 0"
            else if a ≤ P then s!", when bit {Synth.letter (a - 1) false} is 1 and all others are 0"
            else ", when one free input clock is high and all others are low"
          throw ⟨col, s!"pin {pin} is {what}, which is not as drawn{who}", seen⟩
        else return (c', seen)
  -- every state that the breaks so far can have led to, with the outputs on the way
  let mut now := #[(begin u F tx, #[])]
  let mut k := P
  for col in [0:d.width] do
    if !d.okAt P col then
      let text := if col ∈ d.breaks then "a break with an input that may have any level, or " else ""
      throw ⟨col, text ++ "a cell that its pin cannot show, or two lines on one pin that contradict each other", ((now[0]?.map (·.2)).getD #[])⟩
    for (m, b, r) in d.markedFrom u k [col] do
      let mut next := #[]
      for (c, seen) in now do
        let mut c := c
        let mut seen := seen
        for _ in [0:m] do (c, seen) ← clock col r c seen
        while !next.any (·.1 = c) do
          next := next.push (c, seen)
          if b then (c, seen) ← clock col r c seen
      now := next
    k := k + used (d.len (fun _ => 0) col) (d.insAt col)
  for (c, seen) in now do
    for x in rx do
      if (c.mach x.1).rx ≠ x.2.map (spread u 32) then throw ⟨d.width - 1, "the words for the host are not those of the picture", seen⟩

/-- The outputs of a run as a picture, one character per clock, a `|` between the columns. -/
def redraw (n pin : Nat) (seen : Array (Nat × Nat)) : String := Id.run do
  let mut s := ""
  let mut col := 0
  for (c, X) in seen do
    if c ≠ col then s := s.push '|'; col := c
    s := s.push (outChar n X pin)
  return s

/-! ## Writing it down -/

/-- The options at the head of the Lean file. What the kernel does counts as heartbeats too, so for
a long picture there is no limit. -/
def Input.options (x : Input) : String :=
  let columns := ((x.lines.head?.map fun l => (l.2.2.toList.filter (· ≠ ':')).length).getD 0)
  "set_option maxRecDepth 100000" ++ if columns > 500 || columns * x.unit > 2 ^ 28 then "\nset_option maxHeartbeats 0" else ""

/-- The kind of a line, as a picture file writes it. -/
def sideText : Side → String
  | .drives => "out"
  | .pulls => "pull"
  | .hears => "in"

/-- A number with a comma before every three digits. -/
def commas (n : Nat) : String :=
  let rec go : List Char → String
    | a :: b :: c :: d :: l => go (d :: l) ++ "," ++ String.ofList [c, b, a]
    | l => String.ofList l.reverse
  go (toString n).toList.reverse

/-- So many clocks, in words. -/
def clocks (n : Nat) : String := if n = 1 then "one clock" else s!"{commas n} clocks"

/-- `s` with blanks behind it, `n` characters wide. -/
def pad (n : Nat) (s : String) : String := s.pushn ' ' (n - s.length)

/-- The lines of the picture, one below the other. -/
def art (x : Input) : String :=
  String.intercalate "\n" ((x.lines.zip x.names).map fun (l, n) => s!"  {pad 4 (sideText l.1)} {pad 2 (toString l.2.1)} {pad 6 n} {l.2.2}")

/-- The picture as a file. -/
def Input.text (x : Input) : String :=
  s!"cell {x.unit}\n" ++ (match x.lead with | some n => s!"lead {n}\n" | none => "") ++ art x ++ "\n" ++
    String.join (x.send.map fun s => s!"send {s}\n") ++ String.join (x.get.map fun s => s!"get {s}\n")

/-- A value as Lean source, on one line. -/
def source (α : Type) [Repr α] (x : α) : String := " ".intercalate (fields (toString (repr x)))

/-- An assembler line as Lean source. -/
def lineSource (l : Asm.Line) : String :=
  "{ " ++ (match l.label with | some n => s!"label := some \"{n}\", " | none => "") ++ s!"stmt := {(source _ l.stmt).replace "Corollary.Asm.Stmt" ""}" ++
    (match l.side with | some n => s!", side := some {n}" | none => "") ++ (if l.delay > 0 then s!", delay := {l.delay}" else "") ++ " }"

/-- A Lean name from the name of a file. -/
def ident (s : String) : String :=
  let s := s.map fun c => if c.isAlphanum then c else '_'
  if (s.toList.headD 'x').isDigit then "x" ++ s else s

/-- A program on machine 0: the chip with it, still off, and what the Lean file says about it. -/
structure Image where
  name : String
  chip : ChipState
  pins : List (String × Nat)
  listing : String
  size : Nat
  /-- the definitions for the Lean file, and in them the host's writes and the chip -/
  defs : String
  ws : String
  st : String
  json : Lean.Json

/-- An image with its assembler text. -/
def Image.ofFirmware (name : String) (fw : Firmware) : Image :=
  let c := fw.config
  let prog := "\n        , ".intercalate (fw.program.lines.map lineSource)
  { name, chip := loaded 0 fw, pins := fw.pins, listing := Asm.listing fw.program fw.words, size := fw.words.length
    ws := "(loadW 0 image)", st := "(loaded 0 image)", json := fw.toJson name
    defs := s!"/-- The program and what the host sets up for it. -/
def image : Firmware :=
  \{ program :=
      \{ name := \"{fw.program.name}\", sidesetCount := {fw.program.sidesetCount}, sidesetPindirs := {fw.program.sidesetPindirs}{match fw.program.wrapTarget with | some l => s!", wrapTarget := some \"{l}\"" | none => ""}
        lines :=
        [ {prog} ] }
    config :=
      \{ clkdiv := {source _ c.clkdiv}
        exec := {source _ c.exec}
        shift := {source _ c.shift}
        pins := {source _ c.pins} }
    init := {source _ fw.init}
    initPins := {source _ fw.initPins}
    oeInv := {source _ fw.oeInv}, outInv := {source _ fw.outInv}{match fw.entry with | some l => s!", entry := some \"{l}\"" | none => ""} }" }

/-- An image from a JSON file with the fields of `firmware/*.json`: the writes are those of
`Corollary.loadFirmware`. -/
def Image.ofJson (name : String) (j : Lean.Json) : Except String Image := do
  let nat := fun (j : Lean.Json) (k : String) => j.getObjValAs? Nat k
  let c ← j.getObjVal? "config"
  let words ← j.getObjValAs? (Array Nat) "words"
  let init ← j.getObjValAs? (Array Nat) "init"
  let pins := match j.getObjVal? "pins" with
    | .ok (.obj kvs) => kvs.toList.filterMap fun (k, v) => v.getNat?.toOption.map (k, ·)
    | _ => []
  let origin := (nat j "origin").toOption.getD 0
  let start := (nat j "init_pinctrl").toOption
  let mut ws : Array (BitVec 7 × Word) := words.mapIdx fun a w => (Reg.imem (origin + a), BitVec.ofNat 32 w)
  for (a, v) in [(Reg.smClkdiv 0, ← nat c "clkdiv"), (Reg.smExecCtrl 0, ← nat c "execctrl"), (Reg.smShiftCtrl 0, ← nat c "shiftctrl"),
      (Reg.smPinCtrl 0, start.getD (← nat c "pinctrl"))] do ws := ws.push (a, BitVec.ofNat 32 v)
  for (a, v) in [(Reg.smCrcPoly 0, ← nat c "crcpoly"), (Reg.gpioOeInv, ← nat j "oe_inv"), (Reg.gpioOutInv, ← nat j "out_inv"),
      (Reg.gpioInInv, ← nat j "in_inv")] do if v ≠ 0 then ws := ws.push (a, BitVec.ofNat 32 v)
  for w in init do ws := ws.push (Reg.smInstr 0, BitVec.ofNat 32 w)
  if start.isSome then ws := ws.push (Reg.smPinCtrl 0, BitVec.ofNat 32 (← nat c "pinctrl"))
  ws := ws.push (Reg.smAddr 0, BitVec.ofNat 32 (← nat j "entry"))
  let rows := ",\n    ".intercalate (ws.toList.map fun (a, v) => s!"({source _ a}, {source _ v})")
  return {
    name, pins, size := words.size, json := j
    chip := ((applyWrites {} (ws.toList.map fun w => .write w.1 w.2)).step (BitVec.allOnes 20) none).1
    listing := (j.getObjValAs? String "listing").toOption.getD ""
    ws := "writes", st := "chip"
    defs := s!"/-- What the host writes over SPI: the program and its configuration. -/
def writes : List (BitVec 7 × Word) := [
    {rows}]

/-- The chip after these writes. -/
def chip : ChipState := ((applyWrites \{} (writes.map fun w => .write w.1 w.2)).step (BitVec.allOnes 20) none).1" }

/-- What the host does with a program: the clocks before the first cell, the words that it sends and
the words that it gets. -/
structure Use where
  lead : Nat
  tx : List String
  rx : List String
  /-- the program plays what the host sends -/
  plays : Bool := false

/-- What the host does, in the form that the theorems of the generated file take, with each word as
a list of characters. -/
def Use.choice (p : Use) : Choice := { lead := p.lead, tx := p.tx.map (·.toList), rx := p.rx.map (·.toList) }

/-- What the file says about its words, where a picture may come at any time. -/
def Input.use (x : Input) : Use := { lead := x.lead.getD 0, tx := x.send, rx := x.get }

/-- Why the file does not allow the words of the program, if it does not. -/
def refusal (x : Input) (p : Use) : Option String :=
  let here := s!"the program {if p.tx.isEmpty then "takes no word" else s!"takes {" ".intercalate p.tx}"} and {if p.rx.isEmpty then "gives none" else s!"gives {" ".intercalate p.rx}"}"
  if x.page.allows p.choice then none
  else if !x.send.isEmpty && x.send ≠ p.tx || !x.get.isEmpty && x.get ≠ p.rx then some s!"{here}, and the file wants other words"
  else if x.lead.any (· ≠ p.lead) then some s!"the program needs {p.lead} clocks before the first cell, and the file wants others"
  else some s!"{here}; without `send` and `get` in the file only bits that the chip shows can go out, and every bit that comes in has to be in a word for the host"

/-- How the next frame can follow. -/
inductive Next where
  /-- After so many clocks the program is back at its `pull`, and the bits of these groups may
  differ then from how they were loaded. The next frame begins `next` clocks after this one at the
  earliest, because the host sends the words over SPI once the machine is on, and that takes its
  time. The first `whole` of `all` clocks are over before it can move a pin, and the outputs are at
  rest in all the others. -/
  | word (clocks : Nat) (groups : List (List Nat)) (next whole all : Nat)
  /-- When the picture is over the next one may follow at once, if its words are there. The bits of
  these groups may differ then from how they were loaded, and so may the levels of these pins in the
  synchronizer, and the program is where it was at the start or at one of these places. -/
  | wires (groups : List (List Nat)) (pins : List Nat) (stops : List Stop)

/-- The places `l` in groups that have changed in the same lanes. `v` says in which lanes a place
has changed. -/
def together {α : Type} [DecidableEq α] (v : Nat → α) (l : List Nat) : List (List Nat) :=
  (l.foldl (fun (gs : List (α × List Nat)) q =>
    if gs.any (·.1 = v q) then gs.map fun g => if g.1 = v q then (g.1, g.2 ++ [q]) else g else gs ++ [(v q, [q])]) []).map (·.2)

/-- Whether the next frame can follow. The program runs from every state in which it may wait at its
`pull`, until it is back there. At first that is the state after loading. As long as it comes back
in another one, the bits that have changed are left free as well. -/
def round (d : Drawing) (P : Nat) (F : ChipState) (tx rx : List (Nat → Level)) : Except String Next := do
  let f ← match tx with
    | [f] => pure f
    | _ => throw "a frame does not take exactly one word"
  if !waits F 0 [] P then throw "the program does not wait for its word at a `pull` that leaves the pins alone"
  let prog := program F
  let sg := d.segments fun _ => 0
  let mut G : List (List Nat) := []
  for _ in [0:20] do
    let P' := P + G.length + 40
    let u := everyLane (d.bitsFrom P' sg + 1)
    let mut c := (homeL u F 0 G P).act (some (.push 0 (spread u 32 f)))
    let mut t := 0
    let mut back := false
    for (n, r) in d.rowsFrom u P' sg do
      let mut left := n
      while left > 0 && !back do
        -- the clocks in which no machine executes are one step, as in `skipRow`
        let X := c.outs u F
        let k := if steadyPads u r.ext X then c.rest F left id else 0
        if k > 0 then
          let pads := stimPads u r.ext X
          c := c.wait F pads (if k = 1 then c.sync1 else pads) k
        else
          let some (_, c') := c.advance u F prog r.ext | throw "what the program does depends on what the last frame has left"
          c := c'
        t := t + max k 1
        left := left - max k 1
        let a := c.mach 0
        back := decide (a.pc = (F.sm 0).pc ∧ a.delay = 0 ∧ a.divCount = 0 ∧ a.execPending = none)
      if back then break
    if !back then throw "the program is not back at its `pull` when the picture is over"
    let v := fun q => ((regL (c.mach 0) c.sh (q / 32) >>> (q % 32)) &&& u) ^^^ if bitAt (F.sm 0) F.shared q then u else 0
    let G' := G.flatMap (together v) ++ together v ((List.range 192).filter fun q => v q ≠ 0 && !G.any (·.contains q))
    if G' = G then
      if d.again P F 0 G t f rx then
        let start := d.start fun _ => 0
        let div := (F.cfg 0).div
        let next := looks div t (327 - div)
        let cut := (List.range d.width).filter fun c => next + d.kept c < start (c + 1)
        if !cut.all d.restsAt then throw s!"after {t} clocks the program looks for the next word, and a frame that begins after {next} cuts off a level of the picture"
        return .word t G next (cut.head?.elim (start d.width) fun c => max (start c) (next + d.kept c)) (start d.width)
      throw "from the state that the last frame has left, the program does something else, or it is back at its `pull` before the pins are as in the rest of the picture"
    G := G'
  throw "every frame leaves another state"

/-- Whether another picture can follow when it is the world outside that decides which of the
pictures `l` comes next, and when. The program runs each of them, with its words in the FIFO, from
every state in which one of them can have left it. -/
def listening (l : List Piece) (P : Nat) (F : ChipState) : Except String Next := do
  if !listens F 0 then throw "the program asks how many words there are, or runs data as an instruction"
  let mut G : List (List Nat) := []
  let mut N : List Nat := []
  let mut D := [atStart F 0]
  for _ in [0:40] do
    let P' := P + G.length + 40
    let mut ends : List (Nat × Chip) := []
    for (x, k) in l.zipIdx 1 do
      let u := everyLane (x.d.bitsFrom P' (x.d.segments fun _ => 0) + 1)
      let some cs := runMarked u F (program F) (x.d.markedFrom u P' (List.range x.d.width))
          (D.map fun q => x.tx.foldl (fun c f => c.act (some (.push 0 (spread u 32 f)))) (restL u F 0 G N P q))
        | throw (if l.length = 1 then "from the state that the last picture has left, the program does something else"
            else s!"from a state that one of the pictures has left, the program does something else than picture {k}")
      ends := ends ++ cs.map fun c => (u, c)
    let changed := fun (u X i : Nat) (b : Bool) => ((X >>> i) &&& u) ^^^ if b then u else 0
    let v := fun (q : Nat) => ends.map fun ((u, c) : Nat × Chip) => changed u (regL (c.mach 0) c.sh (q / 32)) (q % 32) (bitAt (F.sm 0) F.shared q)
    let G' := G.flatMap (together v) ++ together v ((List.range 192).filter fun q => (v q).any (· ≠ 0) && !G.any (·.contains q))
    -- a pin whose level depends on the payload or on an open cell is free, and the others are as
    -- the runs have them
    let N' := (List.range 20).filter fun i => N.contains i ||
      ends.any fun ((u, c) : Nat × Chip) => sameFlag u (c.sync1 >>> i) = none || sameFlag u (c.sync2 >>> i) = none
    if N' ≠ N then
      G := G'
      N := N'
      D := [atStart F 0]
      continue
    let levels := fun (u X : Nat) (start : BitVec 20) => BitVec.ofNat 20 (((List.range 20).map fun i =>
      if (if N.contains i then start.getLsbD i else sameFlag u (X >>> i) = some true) then 2 ^ i else 0).foldl (· + ·) 0)
    let D' := (D ++ ends.map fun ((u, c) : Nat × Chip) =>
      (⟨(c.mach 0).pc, (c.mach 0).divCount, levels u c.sync1 F.sync1, levels u c.sync2 F.sync2⟩ : Stop)).eraseDups
    if G' = G && D' = D then
      if hears P F 0 G N D.tail l then return .wires G N D.tail
      if ends.any fun ((_, c) : Nat × Chip) => (c.mach 0).txStall then
        throw s!"the program asks for its next word before {if l.length = 1 then "the picture" else "a picture"} is over"
      throw (if l.length = 1 then "when the picture is over, the program is somewhere else than at the start"
        else "when one of the pictures is over, the program is somewhere else than at the start, or it has not taken its words")
    G := G'
    D := D'
  throw "every picture leaves another state"

/-- Places as Lean source: runs of them as ranges. -/
def places (l : List Nat) : String :=
  let runs := l.foldl (fun (rs : List (Nat × Nat)) q => match rs with
    | (a, n) :: rest => if q = a + n then (a, n + 1) :: rest else (q, 1) :: rs
    | [] => [(q, 1)]) []
  " ++ ".intercalate (runs.reverse.map fun (a, n) => if n < 3 then toString (List.range' a n) else s!"List.range' {a} {n}")

/-- A number as Lean source, in hexadecimal. -/
def hex {w : Nat} (v : BitVec w) : String := "0x" ++ String.ofList (Nat.toDigits 16 v.toNat)

/-- The theorem about any number of frames, if there is one. `l` are the pictures with their
choices. -/
def framesText (im : Image) (p : Use) (P : Nat) (next : Except String Next) (breaks : Bool) (choices l : String) : String :=
  match next, p.tx with
  | .ok (.word clocks groups next whole all), [w] => s!"/-- Frame after frame: one more evaluation, of the first {clocks} clocks, from every state in which the program comes back to its `pull`.  Each list has
places of bits that have changed together since the program was loaded; place `32 * r + i` is bit `i` of X, Y, ISR, CRC, the levels or the
directions of the pins, for `r` from 0 to 5. -/
theorem again : (page.piece choice).d.again {P} (switched {im.st} 1) 0 [{", ".intercalate (groups.map places)}] {clocks} (.ofText \"{w}\") (page.piece choice).rx = true := by
  decide +kernel

/-- Any number of words, each with a payload in the form that `choice` has, sent over SPI at any times once the machine is on, as long as the host keeps up and no word is lost, and any inputs that are high until the machine is on and fit the picture in the first {clocks} clocks of each frame.  Each word gives the picture{if breaks then ", with its breaks at their shortest" else ""}, from the clock on in which the program looks for a word and finds it.  It looks from {clocks} clocks after the
start of a frame on, and the next frame begins {next} clocks after it at the earliest.  {if whole = all then s!"All {all} clocks of the picture are over before it moves a pin, so it cuts nothing off." else
  s!"It can cut off clocks in which the outputs are at rest, but none of the first {whole} of {all}, and no others."}  All of this is about the clocks of
the session, which has to last until the program looks for a word again.  {if clocks = all then "The last picture is over by then too." else
  s!"If it ends right then, {clocks} clocks of the last picture are in it, and if it goes on until the picture is over, all {all}."}  In between the pins are as in the first column, and what the
host reads are the words of the frames in order.  `Piece.Repeats` and `Drawing.Repeats` say it in full. -/
theorem frames : Says source {choices} fun l => ∀ x ∈ l, x.Repeats {im.ws} {clocks} {((switched im.chip 1).cfg 0).div} {whole} :=
  reads.one (Piece.repeats loads (by decide +kernel) rfl (by decide +kernel) again)

"
  | .ok (.wires groups pins stops), _ => s!"/-- One picture after the other: one more evaluation, from every state in which the last picture can have left the program.  The first lists have
places of bits that have changed together since the program was loaded; place `32 * r + i` is bit `i` of X, Y, ISR, CRC, the levels or the
directions of the pins, for `r` from 0 to 5.  Then come the pins that can have any level in the synchronizer, and where the program
can stand besides the place at the start: the instruction, the phase of the clock divider and the levels in the synchronizer. -/
theorem again : hears {P} (switched {im.st} 1) 0 [{", ".intercalate (groups.map places)}] {pins} [{", ".intercalate (stops.map fun q => s!"⟨{q.pc.toNat}, {q.phase}, {hex q.sync1}, {hex q.sync2}⟩")}]
    {l} = true := by
  decide +kernel

/-- Any number of pictures, back to back, each with any payload, any inputs that fit it and breaks of any length, while the host
{if p.tx.isEmpty then "reads what has come in" else "writes the next words and reads what has come in"}, as often as it likes.  If all inputs are high until the machine is on{if p.tx.isEmpty then "" else ", the words of each picture are there when it begins"} and no word was lost, the
outputs are as drawn in every picture, and what the host reads are the words of the pictures in order.  `Hears` says it in full. -/
theorem frames : Says source {choices} fun l => Hears l {im.ws} 0 1 := reads.says (hears_on_pins loads again)

"
  | _, _ => ""

/-- What the first lines of the generated file say about any number of frames, in short. -/
def framesShort : Next → String
  | .word n _ _ whole all => "`again` and `frames` are about any number of frames, one for each word that the host sends once the machine is on.  " ++
      (if n = all then "" else s!"The session can end when the program looks for the next word, and then only the first {commas n} of the {commas all} clocks of the last picture are in it.  ") ++
      if whole = all then "The next frame cuts nothing off." else
        s!"If the next word is there early, the next frame can cut off what comes after the first {commas whole} of the {commas all} clocks, in which the outputs are at rest."
  | .wires .. => "`again` and `frames` are about any number of these pictures, one right after the other, and each is there in full."

/-- How long the cells of a picture are. The first one is longer than the others. -/
def cellsText (x : Input) (p : Use) : String := s!"{clocks x.unit} per cell{if p.lead = 0 then "" else s!" and {p.lead} more for the first"}"

/-- The first line about a picture, before there is a program. If the file does not say how much
longer the first cell is, it is at least one clock, because no program can change a pin before
that. -/
def Input.headline (x : Input) : String :=
  s!"{x.name}: {cellsText x x.use}{if x.lead.isNone then " and at least 1 more for the first" else ""}, {payload x} payload bits"

/-- How long the first cell is with this program. If it has a break, that is its shortest length. -/
def firstCellText (x : Input) (p : Use) : String :=
  s!"the first cell takes {if (x.drawing p.lead).breaks.contains 0 then "at least " else ""}{clocks (x.unit + p.lead)}"

/-- The characters of a text as Lean source. -/
def charsSource (s : String) : String := s!"[{", ".intercalate (s.toList.map Char.quote)}]"
/-- Several texts as Lean source. -/
def textsSource (l : List String) : String := s!"[{", ".intercalate (l.map fun s => s!"\"{s}\".toList")}]"

/-- A page as Lean source, with `name` as in `Input.page`. -/
def pageSource (x : Input) (name : String := "") : String :=
  let words := fun (field : String) (l : List String) => if l.isEmpty then "" else s!"\n    {field} := {textsSource l}"
  let rows := (x.lines.zip x.names).map fun ((side, pin, cells), name) =>
    s!"⟨.{match side with | .drives => "drives" | .pulls => "pulls" | .hears => "hears"}, {pin}, {charsSource name}, {charsSource cells}⟩"
  "{ " ++ (if name = "" then "" else s!"name := {charsSource name}\n    ") ++ s!"unit := {x.unit}" ++ (match x.lead with | some n => s!"\n    lead := some {n}" | none => "") ++
    words "send" x.send ++ words "get" x.get ++ s!"\n    rows := [\n      {",\n      ".intercalate rows}] }"

/-- A choice as Lean source. -/
def choiceSource (p : Use) : String := s!"\{ lead := {p.lead}, tx := {textsSource p.tx}, rx := {textsSource p.rx} }"

/-- The last lines of a file: no other axioms. -/
def gateText (names : List String) : String := s!"run_cmd Corollary.Axioms.check `Wave [{", ".intercalate (names.map ("``" ++ ·))}] [`Rtl]"

/-- The Lean file with the picture, the program and the theorems. `path` is the picture file, seen
from the directory of the Lean file. -/
def leanFile (x : Input) (im : Image) (p : Use) (P : Nat) (next : Except String Next) (path : String) : String :=
  let more := next matches .ok _
  let short := match next with | .ok r => "\n" ++ framesShort r | .error _ => ""
  s!"import Wave.Meets
import Corollary.Axioms.Check

/-!
# {x.name}

Written by `lake exe draw` for the picture in `{path}`, {cellsText x p}:

```
{art x}
```

Lean reads that file itself (`source`), and the theorems are about what `Wave.read` finds in it.  This file adds the program and the proofs.

`meets` checks the program for every payload and every input at once; `on_pins` is the statement about the netlists of the Verilog.{short}
The last line fails if a theorem depends on an axiom other than the three of Lean's logic and those that `bv_decide` adds in the proofs about the netlists.
-/

open Corollary Corollary.Asm Corollary.Programs Corollary.Lanes Corollary.Proofs Rtl.Chip Wave

namespace Drawn.{ident x.name}

{x.options}

/-- The picture file. -/
def source : String := include_str \"{path}\"

/-- What it says, cell by cell. -/
def page : Page :=
  {pageSource x}

/-- What it leaves open: the clocks that the first cell lasts longer, the words that the host sends, and the words that it finds at the end, most significant bit first. -/
def choice : Choice :=
  {choiceSource p}

{im.defs}

/-- The page is what the file says, and the file allows the choice. -/
theorem reads : Reads source [page] [choice] := ⟨_, rfl, by decide +kernel⟩

theorem loads : Boots {im.ws} {im.st} := ⟨by decide +kernel, by decide +kernel⟩

/-- One evaluation for all payloads and all inputs. -/
theorem meets : (page.piece choice).d.check {P} (switched {im.st} 1) ((page.piece choice).tx.map fun f => (0, f)) [(0, (page.piece choice).rx)] = true := by
  decide +kernel

/-- From reset, over the SPI pins: load the program, send the words, switch the machine on.  From that clock on, for every payload, every length of the breaks and every waveform on the input pins that
is high until then and fits the picture, the output pins show the picture, and the host's words are in the RX FIFO at its end.  `Piece.OnPins` says it in full. -/
theorem on_pins : Says source [choice] fun l => ∀ x ∈ l, x.OnPins {im.ws} := reads.one (Piece.on_pins loads (by decide +kernel) meets)

{framesText im p P next x.breaks "[choice]" "[page.piece choice]"}{gateText (["meets", "on_pins"] ++ if more then ["again", "frames"] else [])}

end Drawn.{ident x.name}
"

/-- A picture with its words, for a host. -/
def pictureFields (x : Input) (p : Use) : List (String × Lean.Json) :=
  [("send", .arr (p.tx.toArray.map .str)), ("get", .arr (p.rx.toArray.map .str)), ("cell", x.unit), ("lead", p.lead),
    ("lines", .arr ((x.lines.zip x.names).toArray.map fun (l, n) =>
      .mkObj [("side", sideText l.1), ("pin", l.2.1), ("name", n), ("cells", l.2.2)]))]

/-- What a host needs: the program with its configuration, the words, and the picture. -/
def hostFile (x : Input) (im : Image) (p : Use) : Lean.Json := .mkObj (("firmware", im.json) :: pictureFields x p)

/-- What a host needs for several pictures that one program plays: the program with its
configuration, and the name, the words and the lines of each picture. -/
def hostFiles (xs : List Input) (im : Image) : Lean.Json :=
  .mkObj [("firmware", im.json), ("pictures", .arr (xs.toArray.map fun x =>
    .mkObj (("name", x.name) :: pictureFields x x.use)))]

/-! ## Commands -/

/-- The Lean file for several pictures: the program follows every sequence of them. -/
def sequenceFile (name : String) (xs : List Input) (im : Image) (P : Nat) (next : Next) (path : String) : String :=
  let use : Use := { lead := 0, tx := xs.flatMap (·.send), rx := xs.flatMap (·.get) }
  s!"import Wave.Meets
import Corollary.Axioms.Check

/-!
# {name}

Written by `lake exe draw` for the pictures in `{path}` and a program that was there already:

```
{"\n\n".intercalate (xs.map fun x => s!"{x.name}\n{art x}")}
```

Lean reads that file itself (`source`), and the theorem is about what `Wave.read` finds in it.

`again` is one evaluation for each picture, for every payload and every input.  `frames` says that the netlists of the Verilog follow every sequence of these
pictures.  The last line fails if a theorem depends on an axiom other than the three of Lean's logic and those that `bv_decide` adds in the proofs
about the netlists.
-/

open Corollary Corollary.Asm Corollary.Programs Corollary.Lanes Corollary.Proofs Rtl.Chip Wave

namespace Drawn.{ident name}

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The file with the pictures. -/
def source : String := include_str \"{path}\"

/-- What it says, cell by cell. -/
def pages : List Page := [
  {",\n  ".intercalate (xs.map fun x => pageSource x x.name)}]

/-- Each picture with its own words, most significant bit first. -/
def choices : List Choice := [
  {",\n  ".intercalate (xs.map fun x => choiceSource x.use)}]

{im.defs}

/-- The pages are what the file says. -/
theorem reads : Reads source pages choices := ⟨_, rfl, by decide +kernel⟩

theorem loads : Boots {im.ws} {im.st} := ⟨by decide +kernel, by decide +kernel⟩

{framesText im use P (.ok next) (xs.any (·.breaks)) "choices" "(pages.zipWith Page.piece choices)"}{gateText ["again", "frames"]}

end Drawn.{ident name}
"

/-- The name of a file, without its directory and what comes after the dot. -/
def fileStem (path : String) : String := ((System.FilePath.mk path).fileStem).getD "drawing"

/-- Check a program against the picture: the number of free bits, or, if `explain`, where it goes
wrong and what it does instead. -/
def judge (x : Input) (im : Image) (p : Use) (P : Nat) (explain : Bool := true) : Except (Nat × String) Nat := do
  let d := x.drawing p.lead
  let K := d.bitsFrom P (d.segments fun _ => 0)
  let F := switched im.chip 1
  let tx := p.tx.map fun s => ((0 : Fin 3), Level.ofText s)
  let rx := [((0 : Fin 3), p.rx.map Level.ofText)]
  if d.check P F tx rx then return K
  if !explain then throw (0, "the check fails")
  match follow d P F tx rx with
  | .ok _ => throw (0, "the check fails")
  | .error t =>
      let outs := (x.lines.zip x.names).filter fun l => l.1.1 != .hears
      let pics := outs.map fun (l, n) => s!"  {pad 6 n} {redraw K l.2.1 t.seen}"
      throw (t.column, s!"column {t.column + 1}: {t.text}\nthe program does this, {if x.unit ≤ 40 then "clock by clock" else "level by level"}:\n{"\n".intercalate pics}\n" ++ im.listing)

/-- The clock dividers to try: 1 if an instruction can bridge a cell, otherwise first those that
leave about 8 cycles for one. A break can end in any clock, so it needs divider 1. -/
def dividers (unit : Nat) (breaks : Bool) : List Nat :=
  let ds := (List.range' 1 (unit / 2)).filter fun n => unit % n = 0 && n < 2 ^ 16
  let far := fun n => let u := unit / n; if u ≥ 8 then u - 8 else 2 * (8 - u)
  if breaks then [1] else if unit ≤ 32 then 1 :: ((ds.filter fun n => n ≠ 1).take 2) else
    match (((ds.filter fun n => unit / n ≤ 32).toArray.qsort fun a b => far a < far b).toList.take 4) with
    | [] => [ds.getLastD 1]
    | l => l

/-- The program that plays the picture when the host sends every level of it. -/
def played (x : Input) : Except String (Image × Use × Nat × Nat) := Id.run do
  let mut why := "a picture that is played has no lead of its own"
  if x.lead.all (· = 1) then
    for div in dividers x.unit false do
      match Synth.player (ident x.name) (x.drawing 1) div with
      | .error e => why := e
      | .ok ps => for p in ps do
          let im := Image.ofFirmware x.name p.fw
          let use : Use := { lead := 1, tx := p.tx, rx := p.rx, plays := true }
          if let some e := refusal x use then
            why := e
            continue
          match judge x im use (payload x) with
          | .ok K => return .ok (im, use, payload x, K)
          | .error e => why := e.2
  return .error why

/-- The first plan that meets the picture, or the program that plays it. If there is neither, it
says what is wrong with the plan that comes farthest. -/
def search (x : Input) : Except String (Image × Use × Nat × Nat) := Id.run do
  let mut why := (0, "")
  let P := payload x
  for div in dividers x.unit x.breaks do
    for j in [0, 1, 2, 3, 4, 5, 7] do
      let lead := 1 + div * j
      if x.lead.all (· = lead) then
        match Synth.plans (ident x.name) (x.drawing lead) div j with
        | .error e => if why.2 = "" then why := (0, e)
        | .ok ps => for p in ps do
          let im := Image.ofFirmware x.name p.fw
          let use : Use := { lead, tx := p.tx, rx := p.rx }
          if let some e := refusal x use then
            if why.2 = "" then why := (0, e)
            continue
          -- to say what goes wrong takes long when the picture is long, so there it is done once
          match judge x im use P (why.2 = "" || (x.drawing lead).clocks (fun _ => 0) < 100000) with
          | .ok K => return .ok (im, use, P, K)
          | .error e => if why.2 = "" || e.1 > why.1 then why := e
  match played x with
  | .ok r => return .ok r
  | .error e => return .error s!"{why.2}\nthe host cannot play it either: {e}"

/-- The path to the file `path` from the directory `dir`. -/
def pathFrom (dir path : String) : IO String := do
  let a := (← IO.FS.realPath dir).components
  let b := (← IO.FS.realPath path).components
  let same := ((a.zip b).takeWhile fun (x, y) => x = y).length
  return "/".intercalate (List.replicate (a.length - same) ".." ++ b.drop same)

/-- Say what was found and write the Lean file, which includes the picture file `path`, and the file
for the host. -/
def report (x : Input) (im : Image) (p : Use) (P K : Nat) (path out : String) : IO UInt32 := do
  IO.println im.listing
  IO.println s!"\n{im.size} of 32 words, on machine 0"
  IO.println (firstCellText x p)
  if p.plays then IO.println "it plays what the host sends: every level of the picture, one after the other"
  for s in p.tx do IO.println s!"the host sends  {s}"
  for s in p.rx do IO.println s!"the host gets   {s}"
  let many := if K ≤ 100 then s!" = {commas (2 ^ K)}" else ""
  IO.println s!"\nchecked: {K + 1} runs in one cover 2^{K}{many} combinations of payload and input"
  let next := match round (x.drawing p.lead) P (switched im.chip 1) (p.tx.map Level.ofText) (p.rx.map Level.ofText) with
    | .ok r => .ok r
    | .error e => match listening [{ d := x.drawing p.lead, tx := p.tx.map Level.ofText, rx := p.rx.map Level.ofText }] P (switched im.chip 1) with
      | .ok r => .ok r
      | .error e' => .error (if p.tx.length = 1 then s!"if the host decides when the next one comes, {e}; if the wires do, {e'}" else e')
  match next with
  | .ok (.word clocks _ next whole all) =>
      IO.println s!"frame after frame: it looks for the next word after {commas clocks} clocks, and with words that are sent over SPI once the machine is on the next frame begins after {commas next} at the earliest; {commas whole} of the {commas all} clocks of the picture are over when it moves a pin{
        if whole = all then "" else ", and the outputs are at rest in the others"}{if x.breaks then " (with its breaks at their shortest)" else ""}"
  | .ok (.wires ..) => IO.println s!"frame after frame: when the picture is over the next one can follow at once{if p.tx.isEmpty then "" else ", if its words are there"}"
  | .error e => IO.println s!"no theorem about frame after frame: {e}"
  let file := System.FilePath.mk out / ident x.name
  IO.FS.writeFile (file.addExtension "lean") (leanFile x im p P next (← pathFrom out path))
  IO.FS.writeFile (file.addExtension "json") ((hostFile x im p).pretty ++ "\n")
  IO.println s!"wrote {file}.lean and {file}.json"
  return 0

/-- Read a file with one picture, print the picture, and go on with it. -/
def withInput (path : String) (k : Input → IO UInt32) : IO UInt32 := do
  match Wave.read (← IO.FS.readFile path) with
  | .error e => IO.eprintln s!"{path}: {e}"; return 2
  | .ok [p] =>
      let x := Input.ofPage (fileStem path) p
      IO.println s!"{x.headline}\n\n{art x}\n"
      k x
  | .ok ps => IO.eprintln s!"{path}: there are {ps.length} pictures in the file, and only `draw hear` takes more than one"; return 2

/-- Write a picture that the tool has made as a picture file, and its path. -/
def Input.save (x : Input) (what out : String) : IO String := do
  let path := ((System.FilePath.mk out / ident x.name).addExtension "txt").toString
  let text := s!"# {what}\n{x.text}"
  if (Wave.read text).toOption ≠ some [x.page] then throw (IO.userError s!"{path} would not say what it should")
  IO.FS.writeFile path text
  return path

/-- The picture with one column for each clock. -/
def Input.byClock (x : Input) : Input :=
  { x with
    unit := 1
    lines := x.lines.map fun (side, pin, t) => (side, pin, String.ofList (t.toList.flatMap fun c => if c = ':' then [c] else List.replicate x.unit c)) }

/-- The picture clock by clock, with as many free input cells as the program allows, and the number
of input clocks that are left and of all. A column with a break stays as it is. -/
def widen (x : Input) (im : Image) (p : Use) (P : Nat) : Input × Nat × Nat := Id.run do
  let passes := fun (x : Input) => (x.drawing p.lead).check P (switched im.chip 1) (p.tx.map fun s => ((0 : Fin 3), Level.ofText s))
    [((0 : Fin 3), p.rx.map Level.ofText)]
  let mut x := x.byClock
  let mut known := 0
  let mut all := 0
  for i in [0:x.lines.length] do
    let (side, pin, text) := x.lines.getD i (.drives, 0, "")
    if side == .hears then
      let mut cells := text.toList.toArray
      for c in [0:cells.size] do
        if cells[c]! != ':' then all := all + 1
        if cells[c]! != ':' && cells[c]! != '?' then
          let y := { x with lines := x.lines.set i (side, pin, String.ofList (cells.set! c '?').toList) }
          if cells[c + 1]? != some ':' && passes y then
            x := y
            cells := cells.set! c '?'
          else known := known + 1
  return (x, known, all)

/-- A program for the picture. -/
def prove (path out : String) : IO UInt32 := withInput path fun x => do
  match search x with
  | .error e => IO.println s!"no program: {e}"; return 1
  | .ok (im, p, P, K) => report x im p P K path out

/-- The program that plays the picture. -/
def play (path out : String) : IO UInt32 := withInput path fun x => do
  match played x with
  | .error e => IO.println s!"no program: {e}"; return 1
  | .ok (im, p, P, K) => report x im p P K path out

/-- A program for the picture, and the clocks in which it looks at its inputs. -/
def eye (path out : String) : IO UInt32 := withInput path fun x => do
  match search x with
  | .error e => IO.println s!"no program: {e}"; return 1
  | .ok (im, p, P, _) =>
      let (y, known, all) := widen x im p P
      let y := { y with name := x.name ++ "_eye" }
      IO.println s!"clock by clock, with ? wherever the input may do anything:\n\n{art y}\n"
      IO.println s!"the level of an input matters in {known} of {all} clocks\n"
      let d := y.drawing p.lead
      report y im p P (d.bitsFrom P (d.segments fun _ => 0)) (← y.save s!"{x.name}, clock by clock, with ? wherever the input may do anything" out) out

/-- The level on the wire in one cell, when the chip shows `a` and `b` comes from outside. -/
def meet (side : Side) (a b : Char) : Char :=
  if b = '?' then a else if a = '.' || a = '?' || (side == .pulls && a = '-') then b else a

/-- The picture in which every line that the chip acts on has a level in the first column: low where
the picture says nothing. -/
def Input.closed (x : Input) : Input :=
  { x with lines := x.lines.map fun (side, pin, t) => (side, pin, if side != .hears && t.startsWith "?" then "_" ++ String.ofList (t.toList.drop 1) else t) }

/-- The picture for a chip that only listens to these wires. Every line comes from outside, and the
first column lasts until something happens. -/
def Input.heard (x : Input) : Except String Input := do
  let mut lines := #[]
  let mut names := #[]
  for ((side, pin, t), n) in x.lines.zip x.names do
    if 8 ≤ pin && pin < 15 then throw s!"pin {pin} is an output of every chip, so nobody can listen there; draw the line on pins 0 to 7"
    let other := x.lines.find? fun l => l.2.1 = pin && (l.1 == .hears) != (side == .hears)
    -- a pin with a line in each direction is one wire
    if side == .hears && other.isSome then continue
    let cells := match other with
      | some o => (t.toList.zip o.2.2.toList).map fun (a, b) => meet side a b
      | none => t.toList
    let cells := if cells[1]? = some ':' then cells else cells.take 1 ++ ':' :: cells.drop 1
    lines := lines.push (Side.hears, pin, String.ofList cells)
    names := names.push n
  return { x with name := x.name ++ "_heard", lead := none, send := [], get := [], lines := lines.toList, names := names.toList }

/-- A program that listens to what the picture shows. -/
def listen (path out : String) : IO UInt32 := withInput path fun x => do
  match x.closed.heard with
  | .error e => IO.println s!"no program: {e}"; return 1
  | .ok y =>
    IO.println s!"for a chip that only listens:\n\n{art y}\n"
    match search y with
    | .error e => IO.println s!"no program: {e}"; return 1
    | .ok (im, p, P, K) => report y im p P K (← y.save s!"{x.name}, for a chip that only listens" out) out

/-- Why the picture cannot be the sending end of `Wave.Drawing.arrives`, if it cannot. -/
def Input.noSender (x : Input) : Option String :=
  if x.lines.any (·.1 == .hears) then some "the chip has to act on every line"
  else if x.lines.any (·.2.2.contains ':') then some "a sender that waits for somebody has no other end here"
  else none

/-- The longest drawing, in clocks, for which `link` also looks at two clocks. The time and the
memory that Lean's kernel needs there grow with the square of the length. -/
def apartLimit : Nat := 4096

/-- How far the sender's clock may be from the listener's, in thousandths, so that this listener
still finds every word: the most for which the check of `Drawing.heardApart` succeeds, up to a
tenth. -/
def Input.apart (x : Input) (b : Image) (p q : Use) (P : Nat) : Nat := Id.run do
  if apartLimit < (x.drawing p.lead).clocks (fun _ => 0) then return 0
  let fine := fun e => ((x.drawing p.lead).heardApart q.lead (1000 - e) (1000 + e) 1000).check P (switched b.chip 1) [] [((0 : Fin 3), q.rx.map Level.ofText)]
  -- it's between `good` and `bad`, because clocks that may be farther apart only leave more levels
  -- open
  let mut good := 0
  let mut bad := 101
  while good + 1 < bad do
    let e := (good + bad) / 2
    if fine e then good := e else bad := e
  return good

/-- `e` thousandths in percent. -/
def percent (e : Nat) : String := if e % 10 = 0 then s!"{e / 10}" else s!"{e / 10}.{e % 10}"

/-- The Lean file for both ends of a picture. `e` is `Input.apart`. -/
def linkFile (x : Input) (a b : Image) (p q : Use) (P e : Nat) (path : String) : String :=
  let on := fun (who ws : String) => ws.replace "image" (who ++ ".image")
  let apart := e ≠ 0
  s!"import Wave.{if apart then "Clocks" else "Meets"}
import Corollary.Axioms.Check

/-!
# {x.name}, both ends

Written by `lake exe draw link` for the picture in `{path}`, {cellsText x p}:

```
{art x}
```

Lean reads that file itself (`source`), and the theorem is about what `Wave.read` finds in it.

One program does what the picture shows, the other one listens to it.  `arrives` joins two copies of the Verilog by these wires: whatever one host sends, the
other host finds it.{if apart then s!"  `arrives_apart` says that for two chips with a clock of their own, if these differ by at most {percent e} %." else ""}
-/

open Corollary Corollary.Asm Corollary.Programs Corollary.Lanes Corollary.Proofs Rtl.Chip Wave

namespace Drawn.{ident x.name}

{x.options}

/-- The picture file. -/
def source : String := include_str \"{path}\"

/-- What it says, cell by cell. -/
def page : Page :=
  {pageSource x}

/-- What it leaves open for the sender: the clocks that the first cell lasts longer and the word that its host sends, most significant bit first. -/
def choice : Choice :=
  {choiceSource { p with rx := [] }}

/-- The word that the other host finds at the end, most significant bit first. -/
def received : List (Nat → Level) := [{", ".intercalate (q.rx.map fun s => s!".ofText \"{s}\"")}]

/-- The page is what the file says, and the file allows the choice. -/
theorem reads : Reads source [page] [choice] := ⟨_, rfl, by decide +kernel⟩

namespace Sender

{a.defs}

theorem loads : Boots {a.ws} {a.st} := ⟨by decide +kernel, by decide +kernel⟩

theorem meets : (page.piece choice).d.check {P} (switched {a.st} 1) ((page.piece choice).tx.map fun f => (0, f)) [] = true := by decide +kernel

end Sender

namespace Listener

{b.defs}

theorem loads : Boots {b.ws} {b.st} := ⟨by decide +kernel, by decide +kernel⟩

theorem meets : ((page.piece choice).d.heard {q.lead}).check {P} (switched {b.st} 1) [] [(0, received)] = true := by decide +kernel
{if apart then s!"
theorem meets_apart : ((page.piece choice).d.heardApart {q.lead} {1000 - e} {1000 + e} 1000).check {P} (switched {b.st} 1) [] [(0, received)] = true := by decide +kernel
" else ""}
end Listener

/-- Two chips on the wires of the picture, each wire with a pull-up, and one clock for both.  The listener is switched on, and the sender {if q.lead ≤ p.lead then "in the same clock or later" else
  s!"at least {clocks (q.lead - p.lead)} later"}; until then the wires have the
levels of the first column.  Then for every payload the word in the listener's RX FIFO, when the picture is over, has every bit where `received` has its letter, and every bit that the sender's host has sent is in it.
`Piece.Arrives` says it in full. -/
theorem arrives : Says source [choice] fun l => ∀ x ∈ l, x.Arrives {on "Sender" a.ws} {on "Listener" b.ws} {q.lead} received :=
  reads.one (Piece.arrives Sender.loads Listener.loads (by decide +kernel) Sender.meets Listener.meets)
{if apart then s!"
/-- The same for two chips with a clock of their own.  In every stretch of the run the sender does {percent (1000 - e)} to {percent (1000 + e)} % as many clocks as the listener, give or take one, and this may change on
the way.  The listener is switched on at least {clocks q.lead} before the sender, and when the sender is switched on it has not come to the first edge of the picture yet.  `Piece.ArrivesApart` says it in full. -/
theorem arrives_apart : Says source [choice] fun l => ∀ x ∈ l, x.ArrivesApart {on "Sender" a.ws} {on "Listener" b.ws} {q.lead} {1000 - e} {1000 + e} 1000 received :=
  reads.one (Piece.arrives_apart Sender.loads Listener.loads (by decide +kernel) Sender.meets Listener.meets_apart)
" else ""}
{gateText (if apart then ["arrives", "arrives_apart"] else ["arrives"])}

end Drawn.{ident x.name}
"

/-- The command `draw link`: find a program for each end of the wires in a picture, print the two,
and write the Lean file with the theorem that every payload arrives. -/
def link (path out : String) : IO UInt32 := withInput path fun x => do
  let y := x.closed
  if let some e := y.noSender then IO.println s!"no other end: {e}"; return 1
  match y.heard with
  | .error e => IO.println s!"no other end: {e}"; return 1
  | .ok z =>
    match search y, search z with
    | .error e, _ => IO.println s!"no program that sends it: {e}"; return 1
    | _, .error e => IO.println s!"no program that listens to it: {e}"; return 1
    | .ok (a, p, P, _), .ok (b, q, _, _) =>
        IO.println s!"the sender\n{a.listing}\n\nthe listener\n{b.listing}\n"
        IO.println (firstCellText y p)
        for s in p.tx do IO.println s!"one host sends      {s}"
        for s in q.rx do IO.println s!"the other one gets  {s}"
        let path ← if y.lines = x.lines then pure path else
          Input.save { y with name := x.name ++ "_link" } s!"{x.name}, with a level in the first column of every line" out
        let file := System.FilePath.mk out / (ident x.name ++ "_link")
        let e := y.apart b p q P
        let n := (y.drawing p.lead).clocks fun _ => 0
        IO.println (if e ≠ 0 then s!"also for two clocks that differ by at most {percent e} %" else
          "for two chips on one clock" ++ if apartLimit < n then s!"; the check for two clocks stops at {commas apartLimit} clocks, and this drawing has {commas n}" else "")
        IO.FS.writeFile (file.addExtension "lean") (linkFile y a b p q P e (← pathFrom out path))
        IO.FS.writeFile (file.addExtension "json") ((Lean.Json.mkObj [("sender", hostFile y a p), ("listener", hostFile z b q), ("apart", e)]).pretty ++ "\n")
        IO.println s!"wrote {file}.lean and {file}.json"
        return 0

/-- The program with this name, or in this JSON file. -/
def withImage (image : String) (k : Image → IO UInt32) : IO UInt32 := do
  if let some (_, fw) := allFirmware.find? (·.1 = image) then return ← k (.ofFirmware image fw)
  if !(← System.FilePath.pathExists image) then
    IO.eprintln s!"no file and no image {image}; there are {", ".intercalate (allFirmware.map (·.1))}"; return 2
  match Lean.Json.parse (← IO.FS.readFile image) >>= Image.ofJson (fileStem image) with
  | .error e => IO.eprintln s!"{image}: {e}"; return 2
  | .ok im => k im

/-- A program that is there already, against the picture. -/
def compare (path image out : String) : IO UInt32 := withInput path fun x => withImage image fun im => do
  let P := payload x
  let p : Use := { x.use with lead := x.lead.getD 1 }
  if let some e := refusal x p then IO.println s!"{image} does not meet the picture: {e}"; return 1
  match judge x im p P with
  | .error e => IO.println s!"{image} does not meet the picture: {e.2}"; return 1
  | .ok K => report x im p P K path out

/-- A program that is there already, against every sequence of several pictures. -/
def hear (path image out : String) : IO UInt32 := withImage image fun im => do
  match Wave.read (← IO.FS.readFile path) with
  | .error e => IO.eprintln s!"{path}: {e}"; return 2
  | .ok ps =>
      let xs := ps.map fun p => Input.ofPage (.ofList p.name) p
      for x in xs do
        IO.println s!"{x.name}: {cellsText x x.use}\n\n{art x}\n"
        if let some e := refusal x x.use then IO.println s!"{image} does not follow these pictures: in {x.name} {e}"; return 1
      let P := (xs.map payload).foldl max 0
      let pieces := xs.map fun x => (x.page.piece x.use.choice)
      match listening pieces P (switched im.chip 1) with
      | .error e => IO.println s!"{image} does not follow these pictures: {e}"; return 1
      | .ok next =>
          let file := System.FilePath.mk out / ident (fileStem path)
          IO.FS.writeFile (file.addExtension "lean") (sequenceFile (fileStem path) xs im P next (← pathFrom out path))
          IO.FS.writeFile (file.addExtension "json") ((hostFiles xs im).pretty ++ "\n")
          IO.println s!"{image} follows every sequence of these {xs.length} pictures\nwrote {file}.lean and {file}.json"
          return 0

/-- How a program ends that `watch` looked at. -/
inductive Ending where
  /-- it waits, and nothing will change any more -/
  | rests
  /-- what it does next depends on the payload -/
  | decides
  /-- it is still running -/
  | runs
  deriving DecidableEq

/-- The outputs of a chip on every clock, for all payloads at once, and the states before each of
these clocks and at the end. It stops when the state comes again after one cycle of the machine,
which is `div` clocks, and after `most` clocks at the latest. -/
def watch (F : ChipState) (P : Nat) (tx : List (Fin 3 × (Nat → Level))) (div most : Nat) : Array Nat × Array Chip × Ending := Id.run do
  let u := everyLane (P + 1)
  let prog := program F
  let E := rep u (BitVec.allOnes 20)
  let mut c := begin u F tx
  let mut before := #[c]
  let mut out := #[]
  for t in [0:most] do
    match c.advance u F prog E with
    | none => return (out, before, .decides)
    | some (X, c') =>
        out := out.push X
        let again := t + 1 ≥ div && before[t + 1 - div]? = some c'
        before := before.push c'
        if again then return (out, before, .rests)
        c := c'
  return (out, before, .runs)

/-- The word whose bits are the 32 letters. -/
def allLetters : String := Synth.wordText ((List.range 32).map fun i => (i, i, false))

/-- The waveform of a program as a picture, for one word from the host and inputs that stay high,
and how the program goes on. If it does not come to rest, the picture ends after `changes` changes
of a level, or before the payload decides. -/
def picture (im : Image) (most changes : Nat) : Except String (Input × Ending) := do
  let tx := [allLetters]
  let F := switched im.chip 1
  let (seen, states, ending) := watch F 32 (tx.map fun s => (0, Level.ofText s)) (F.cfg 0).div most
  let chars := (List.range 15).map fun p => (p, seen.map fun X => outChar 32 X p)
  let turns := (List.range' 1 (seen.size - 1)).filter fun t => chars.any fun (_, l) => l[t]! != l[t - 1]!
  let some first := turns.head? | throw (if ending = .decides then s!"no output changes, and what it does after {seen.size} clocks depends on the payload"
    else "no output changes while the inputs are high")
  let stop := if ending = .rests then seen.size else turns.getD changes seen.size
  let turns := turns.filter (· < stop)
  let unit := (turns.zip turns.tail).foldl (fun g (a, b) => Nat.gcd g (b - a)) 0
  let unit := if unit = 0 then max 1 (min first (stop - first)) else unit
  -- the first column ends at the first change
  let unit := ((List.range' 1 (min unit first)).filter fun k => unit % k = 0).getLastD 1
  let lead := first - unit
  let cells := if ending = .rests then (stop - lead + unit - 1) / unit + 1 else (stop - lead) / unit
  let shown := chars.map fun (p, l) => (p, String.ofList ((List.range cells).map fun c => l.getD (lead + unit * c) (l.back?.getD '?')))
  if shown.any fun (_, l) => l.contains '*' then throw "a level is a mixture of payload bits, or a line is let go depending on the payload"
  if lead + unit * cells < 3 then throw s!"what it does after {seen.size} clocks depends on the payload"
  let lines := (shown.filter fun (p, l) => l.toList.any fun c => if p < 8 then c ≠ '.' else c ≠ l.front).map fun (p, l) =>
    ((if p < 8 && !l.contains '-' && l.contains '.' then Side.pulls else Side.drives), p, l)
  if lines.isEmpty then throw "no output changes for the length of a cell"
  let label := fun p => ((im.pins.find? (·.2 = p)).map (·.1)).getD s!"pin{p}"
  -- the words that the host finds at the end of the picture
  let found := ((states[lead + unit * cells]?.orElse fun _ => states.back?).map fun c => (c.mach 0).rx).getD []
  let get := found.map fun w => String.ofList ((List.range 32).reverse.map fun i => cellChar 32 (fun a => w.testBit (64 * a + i)) fun _ => true)
  if get.any (·.contains '*') then throw "a word for the host is a mixture of payload bits"
  return ({ name := im.name, unit, lead := some lead, lines, names := lines.map fun l => label l.2.1, send := tx, get }, ending)

/-- Print the pictures of programs, in the format of a picture file. -/
def display (images : List String) (out : String) : IO UInt32 := do
  let mut code := 0
  for image in images do
    if images.length > 1 then IO.println s!"=== {image}"
    code := max code (← withImage image fun im => do
      match picture im 4000 64 with
      | .error e => IO.println s!"no picture: {e}"; return 1
      | .ok (x, ending) =>
          let after := match ending with
            | .rests => ""
            | .runs => "# and it goes on\n"
            | .decides => "# what it does next depends on the payload\n"
          let file := x.text ++ after
          IO.println file
          if out ≠ "." then IO.FS.writeFile (System.FilePath.mk out / (fileStem image ++ ".txt")) file
          return 0)
  return code

/-- The arguments without `-o <directory>`, and the directory. -/
def outDir : List String → List String × String
  | "-o" :: dir :: rest => ((outDir rest).1, dir)
  | a :: rest => let (l, dir) := outDir rest; (a :: l, dir)
  | [] => ([], ".")

/-- What `draw` prints if it's called in any other way. -/
def usage : String := "draw prove <picture>... [-o <directory>]       a program for each picture, and a Lean file with the theorem
draw play <picture> [-o <directory>]           the same, with a host that sends every level and a program that only keeps the time
draw eye <picture> [-o <directory>]            the same, with every input clock left open that the program does not look at
draw check <picture> <image> [-o <directory>]  the same for a program that is there already
draw hear <pictures> <image> [-o <directory>]  the same for a file with several pictures, which may come in any order
draw show <image>... [-o <directory>]          the picture of a program that is there already
draw listen <picture> [-o <directory>]         a program for a chip that only listens to these wires, and its theorem
draw link <picture> [-o <directory>]           a program for each end of the wires, and the theorem that every payload arrives
An image is the name of a shipped program or a JSON file from tools/pio2corollary.py."

end Draw

/-- The command line. -/
def main (args : List String) : IO UInt32 := do
  match Draw.outDir args with
  | ("prove" :: path :: paths, out) =>
      let mut code := 0
      for p in path :: paths do
        if !paths.isEmpty then IO.println s!"=== {p}"
        code := max code (← Draw.prove p out)
      return code
  | (["play", path], out) => Draw.play path out
  | (["eye", path], out) => Draw.eye path out
  | (["check", path, image], out) => Draw.compare path image out
  | (["hear", path, image], out) => Draw.hear path image out
  | (["listen", path], out) => Draw.listen path out
  | (["link", path], out) => Draw.link path out
  | ("show" :: image :: images, out) => Draw.display (image :: images) out
  | _ => IO.eprintln Draw.usage; return 2
