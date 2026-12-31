import Wave.Text
import Corollary.Programs

/-!
# Finding a program for a waveform

`plans` proposes programs for one state machine that do what a drawing shows. Nothing here has to be
trusted, because `Drawing.check` decides which of them is right, if any. This is how a program is
made:

* Lines with payload bits go out with `out pins`, or through X with `mov pins` if a bit is needed
  twice or inverted. Their constant levels are written with `set pins`.
* The other output lines are side-set, which means that an instruction moves them on the side, or
  they are written with `set pins`.
* Payload bits on input lines are read with `in pins`, in the middle of the cells that show them.
* An edge on an input line that carries no payload is waited for, and so is the edge that starts a
  frame.
* Every instruction has a clock, or a range of clocks if the drawing leaves one. Delays fill the
  rest, and repetitions become loops.

If that doesn't lead to a program and the chip only sends, `player` lets the host send every level
of the drawing.
-/

namespace Wave.Synth

open Corollary Corollary.Asm Corollary.Programs

/-- A default statement, for arrays of lines. -/
instance : Inhabited Stmt := ⟨.nop⟩

/-- A program for a drawing: what the host loads, the clocks before the first cell, the words it
sends for a payload and the words it gets back. A word is text, as in `Level.ofText`. -/
structure Plan where
  fw : Firmware
  lead : Nat
  tx : List String
  rx : List String
  /-- the host sends every level, and the program only keeps the time -/
  plays : Bool := false

/-- Something to do, with the clocks in which the instruction may complete and the one that suits
best. An instruction that `waits` may be issued earlier. -/
structure Job where
  stmt : Stmt
  lo : Nat
  hi : Nat
  pref : Nat
  waits : Bool := false

/-- An instruction with the clock in which it completes. -/
structure Event where
  t : Nat
  stmt : Stmt
  waits : Bool := false
  side : Nat := 0
  deriving Inhabited

/-- Whether two events do the same, whenever they do it. -/
def Event.same (x y : Event) : Bool := reprStr x.stmt == reprStr y.stmt && x.waits == y.waits && x.side == y.side

/-- The changes of a group of lines: the first and the last column with whose start the change may
come, and the new cells. -/
def changes (n : Nat) (g : List (List Cell)) : List (Nat × Nat × List Cell) := Id.run do
  let mut cur := g.map fun l => match l.getD 0 .free with | .free => Cell.low | x => x
  let mut last := 0
  let mut out := #[]
  for c in [1:n] do
    let new := g.map fun l => l.getD c .free
    if (cur.zip new).any fun (x, y) => y != .free && y != x then
      cur := (cur.zip new).map fun (x, y) => if y = .free then x else y
      out := out.push (last + 1, c, cur)
    if new.any (· != .free) then last := c
  return out.toList

/-- Whether the cell shows a payload bit. -/
def Cell.isBit : Cell → Bool
  | .bit _ _ => true
  | _ => false

/-- The cell upside down. -/
def Cell.flip : Cell → Cell
  | .low => .high
  | .high => .low
  | .bit i inv => .bit i !inv
  | x => x

/-- The value of constant cells as a number, the first cell in bit 0. -/
def valueOf (cells : List Cell) : Nat := (cells.zipIdx.map fun (x, i) => if x = .high || x = .float then 2 ^ i else 0).sum

/-- Whether the numbers are neighbours, in order. -/
def neighbours : List Nat → Bool
  | a :: b :: l => b == a + 1 && neighbours (b :: l)
  | _ => true

/-- Split sorted numbers where they are not neighbours. -/
def clusters : List Nat → List (List Nat)
  | [] => []
  | a :: l => match clusters l with
    | (b :: c) :: cs => if b == a + 1 then (a :: b :: c) :: cs else [a] :: (b :: c) :: cs
    | cs => [a] :: cs

/-- The constant level of an input cell. -/
def Cell.steady? : Cell → Option Bool
  | .low => some false
  | .high | .float => some true
  | _ => none

/-- The runs of one payload bit on an input line: bit, inverse, first and last column. -/
def bitRuns (n : Nat) (cells : List Cell) : List (Nat × Bool × Nat × Nat) := Id.run do
  let mut out := #[]
  let mut c := 0
  while c < n do
    match cells.getD c .free with
    | .bit i inv =>
        let mut e := c
        while e + 1 < n && cells.getD (e + 1) .free == .bit i inv do e := e + 1
        out := out.push (i, inv, c, e)
        c := e + 1
    | _ => c := c + 1
  return out.toList

/-- A clock for every job: first those without a choice, then the others, as near as possible to
where they fit best, and in one of the clocks `busy` if they can, because an instruction is needed
there anyway. -/
def place (jobs : Array Job) (busy : List Nat) : Except String (Array Event) := do
  let mut used : Array Nat := #[]
  let mut out : Array Event := #[]
  for j in jobs do
    if j.lo > j.hi then throw s!"clock {j.lo}: no time for an instruction"
    if j.lo = j.hi then
      if used.contains j.lo then throw s!"two instructions are needed in clock {j.lo}"
      used := used.push j.lo
      out := out.push { t := j.lo, stmt := j.stmt, waits := j.waits }
  for j in (jobs.filter fun j => j.lo < j.hi).qsort fun a b => a.hi < b.hi do
    let free := (List.range' j.lo (j.hi + 1 - j.lo)).filter fun t => !used.contains t
    let shared := free.filter busy.contains
    let free := if shared.isEmpty then free else shared
    let dist := fun t => if t ≥ j.pref then 2 * (t - j.pref) else 2 * (j.pref - t) + 1
    match free.foldl (fun b t => match b with | none => some t | some b => if dist t < dist b then some t else some b) none with
    | none => throw s!"no clock left between {j.lo} and {j.hi}"
    | some t => used := used.push t; out := out.push { t, stmt := j.stmt, waits := j.waits }
  return out

/-- A repetition: `times` times the `len` events from `first` on. The free clocks between two passes
come at the end of a pass, or at its start with `early`. In that case the last pass leaves them to
what comes next. -/
structure Loop where
  first : Nat
  len : Nat
  times : Nat
  early : Bool := false

/-- The free clocks before event `i`. -/
def gap (ev : Array Event) (i : Nat) : Nat := if i = 0 then ev[0]!.t else ev[i]!.t - ev[i - 1]!.t - 1

/-- How often the `len` events from `s` on come again, before event `hi`. -/
def repeats (ev : Array Event) (hi s len : Nat) : Nat := Id.run do
  let ok := fun (r : Nat) => s + (r + 1) * len ≤ hi && (List.range len).all fun j =>
    let a := ev[s + j]!
    let b := ev[s + r * len + j]!
    a.same b && (if j = 0 then gap ev (s + r * len) ≥ 1 && (a.waits || gap ev (s + r * len) == gap ev (s + len))
      else a.waits || gap ev (s + r * len + j) == gap ev (s + j))
  let mut r := 1
  while r < 32 && ok r do r := r + 1
  return r

/-- The free clocks between two passes. -/
def Loop.between (ev : Array Event) (l : Loop) : Nat := if ev[l.first]!.waits then 1 else gap ev (l.first + l.len)

/-- The free clocks that a loop takes after its last event. -/
def Loop.tail (ev : Array Event) (l : Loop) : Nat := if l.early then 1 else l.between ev

/-- Loops for the events from `lo` to `hi`, those that save most first. -/
partial def loops (ev : Array Event) (lo hi : Nat) : List Loop := Id.run do
  let mut best : Option (Nat × Loop) := none
  for len in [1:(hi - lo) / 2 + 1] do
    for s in [lo:hi] do
      let mut r := repeats ev hi s len
      -- the last pass has to leave the same time after it
      while r > 1 && s + r * len < ev.size && gap ev (s + r * len) < Loop.tail ev { first := s, len, times := r } do r := r - 1
      let saves := (r - 1) * len
      if r > 1 && saves > 2 && (best.all fun b => b.1 < saves) then
        -- a free clock for `set y` between the start of the range and the loop
        if (List.range' lo (s + 1 - lo)).any fun i => gap ev i ≥ 1 then best := some (saves, { first := s, len, times := r })
  match best with
  | none => []
  | some (_, l) => loops ev lo l.first ++ [l] ++ loops ev (l.first + l.len * l.times) hi

/-- The lines of the program. -/
structure Code where
  lines : Array Asm.Line := #[]
  now : Nat := 0
  /-- the last line belongs to a loop, so its delay can't change -/
  shut : Bool := false

/-- What the lines have in common: the longest delay, whether they have a side-set, and whether X is
free to count. -/
structure Style where
  maxDelay : Nat
  sided : Bool
  xFree : Bool

/-- Let `k` clocks pass. -/
def Code.pad (c : Code) (y : Style) (k : Nat) : Code := Id.run do
  let mut c := c
  let mut k := k
  if k = 0 then return c
  if !c.shut then
    if let some l := c.lines.back? then
      let d := min k (y.maxDelay - l.delay)
      c := { c with lines := c.lines.pop.push { l with delay := l.delay + d } }
      k := k - d
  let side := (c.lines.back?.bind (·.side)).orElse fun _ => if y.sided then some 0 else none
  let pass := y.maxDelay + 1
  while k > 0 do
    if y.xFree && k > 2 * pass then
      let n := min 32 ((k - 1) / pass)
      let d := min (k - 1 - n * pass) y.maxDelay
      let name := s!"wait{c.lines.size + 1}"
      c := { c with
        lines := (c.lines.push { stmt := .set .x (n - 1), side, delay := d }).push { label := some name, stmt := .jmp .decX name, side, delay := y.maxDelay }
        shut := true }
      k := k - (1 + d + n * pass)
    else
      let d := min (k - 1) y.maxDelay
      c := { c with lines := c.lines.push { stmt := .nop, side, delay := d }, shut := false }
      k := k - (d + 1)
  return c

/-- The program for the events `ev`. It doesn't start again before clock `till`. A counter is set as
late as possible, or as early as possible with `soon`, which brings the program back to its next
edge sooner. -/
def emit (ev : Array Event) (ls : List Loop) (y : Style) (till : Nat) (soon : Bool) : Except String (Array Asm.Line) := do
  let side := fun (e : Event) => if y.sided then some e.side else none
  let put := fun (c : Code) (e : Event) (label : Option String) =>
    let c := if e.waits then c else c.pad y (e.t - c.now)
    { c with lines := c.lines.push { label, stmt := e.stmt, side := side e }, now := e.t + 1, shut := false }
  -- where the counters are set
  let mut sets : Array (Nat × Nat) := #[]
  let mut lo := 1
  let mut owed := 0
  for l in ls do
    let (after, taken) := (lo, owed)
    -- the free clocks at the start of the first pass
    let own := if l.early then l.between ev - 1 else 0
    let places := List.range' after (l.first + 1 - after)
    match (if soon then places else places.reverse).find? fun i =>
        gap ev i ≥ 1 + (if i = after then taken else 0) + if i = l.first then own else 0 with
    | none => throw "no free clock to set a loop counter"
    | some i => sets := sets.push (i, l.times - 1)
    if gap ev l.first < own + if l.first = after then taken else 0 then throw "no time at the start of a loop"
    lo := l.first + l.len * l.times
    owed := l.tail ev
  let mut c : Code := {}
  let mut i := 0
  while i < ev.size do
    let last := if i = 0 then ev[0]!.side else ev[i - 1]!.side
    if let some (_, n) := sets.find? (·.1 = i) then
      c := { c with lines := c.lines.push { stmt := .set .y n, side := if y.sided then some last else none }, now := c.now + 1, shut := false }
    match ls.find? (·.first = i) with
    | none => c := put c ev[i]! none; i := i + 1
    | some l =>
        let own := l.between ev - 1
        if l.early then c := c.pad y (ev[i]!.t - own - c.now); c := { c with now := ev[i]!.t - own }
        let name := s!"loop{c.lines.size}"
        if l.early then
          let d := min (own - 1) y.maxDelay
          c := { c with lines := c.lines.push { label := some name, stmt := .nop, side := if y.sided then some last else none, delay := d }
                        now := c.now + d + 1 }
        for j in [0:l.len] do c := put c ev[i + j]! (if j = 0 && !l.early then some name else none)
        let tail := l.tail ev
        c := c.pad y (tail - 1)
        c := { c with lines := c.lines.push { stmt := .jmp .decY name, side := side ev[i + l.len - 1]! } }
        i := i + l.len * l.times
        c := { c with now := ev[i - 1]!.t + 1 + tail, shut := true }
  return (c.pad y (till - c.now)).lines

/-- Programs for the events `ev`, the short ones first, each with the label of the first line to
which it returns, if it has one. If everything after the first event is one repetition that begins
with an edge, the program needs no counter, because it starts again for every pass. Otherwise a loop
may begin at the first event that comes again or a few events later, have its free clocks at either
end, and set its counter late or soon. -/
def programs (ev : Array Event) (y : Style) (till : Nat) (endless : Bool) : Except String (List (Array Asm.Line × Option String)) := do
  let mut found := #[]
  let mut why := none
  if endless && ev[0]!.waits then if let [l] := loops ev 1 ev.size then
    if l.first = 1 && ev[1]!.waits && l.len * l.times + 1 = ev.size then
      let t := ev[1]!.t
      let body ← emit ((ev.extract 1 (1 + l.len)).map fun e => { e with t := e.t - t }) [] y 0 false
      found := found.push (body, none)
      let start : Asm.Line := { stmt := ev[0]!.stmt }
      found := found.push (#[start] ++ body.mapIdx fun i x => if i = 0 then { x with label := some "again" } else x, some "again")
  for skip in [0, 1, 2, 3] do
    if 1 + skip < ev.size then
      let ls := loops ev (1 + skip) ev.size
      for m in [0:2 ^ ls.length] do
        let ls := ls.zipIdx.map fun (l, i) => { l with early := m.testBit i }
        if ls.all fun l => !l.early || (l.between ev ≥ 2 && !ev[l.first]!.waits) then
          for soon in [false, true] do
            match emit ev ls y till soon with
            | .ok p => found := found.push (p, none)
            | .error e => if why.isNone then why := some e
  let small := found.filter (·.1.size ≤ 32)
  if small.isEmpty then
    match found[0]? with
    | some p => throw s!"{p.1.size} instructions are needed, and there is room for 32"
    | none => throw (why.getD "no program")
  let sorted := (small.zipIdx.qsort fun a b => a.1.1.size < b.1.1.size || (a.1.1.size == b.1.1.size && a.2 < b.2)).toList.map (·.1)
  return sorted.foldl (fun l p => if l.any fun q => reprStr q.1.toList == reprStr p.1.toList then l else l ++ [p]) []

/-- Letters for bits, as in `Cell.ofChar`. -/
def letter (i : Nat) (inv : Bool) : Char :=
  if i < 26 then Char.ofNat ((if inv then 65 else 97) + i) else Char.ofNat (48 + i - 26)

/-- The text of a word from its bits. -/
def wordText (bits : List (Nat × Nat × Bool)) : String :=
  String.ofList ((List.range 32).reverse.map fun p => match bits.find? (·.1 = p) with
    | some (_, i, inv) => letter i inv
    | none => '_')

/-- The words that hold `groups` of `k` bits, the first group first. With `right` the register
shifts right. A word that goes out starts at the end where it leaves the register, and a word that
comes in ends at the end where bits enter it. -/
def words (groups : List (List (Nat × Bool))) (k : Nat) (right out : Bool) : List String := Id.run do
  let per := 32 / k
  let mut res := #[]
  let mut rest := groups
  while !rest.isEmpty do
    let g := rest.take per
    rest := rest.drop per
    let n := g.length
    let pos := fun e j => match right, out with
      | true, true => e * k + j
      | false, true => 32 - (e + 1) * k + j
      | true, false => 32 - (n - e) * k + j
      | false, false => (n - 1 - e) * k + j
    res := res.push (wordText (g.zipIdx.flatMap fun (bits, e) => bits.zipIdx.map fun (b, j) => (pos e j, b.1, b.2)))
  return res.toList

/-- Bits that come in falling order are shifted left, others right. -/
def rising (groups : List (List (Nat × Bool))) : Bool :=
  match groups.head?.bind (·.head?), groups.getLast?.bind (·.head?) with
  | some a, some b => a.1 ≤ b.1
  | _, _ => true

/-- The instructions that give `k` pins from `base` on their first levels and directions, and the
pin configuration for them. With `right`, `out` shifts right. -/
def startWith (pins : PinCtrl) (base k level dirs : Nat) (right : Bool) : Except String (List Op × PinCtrl) :=
  let five := fun (v : Nat) => BitVec.ofNat 5 v
  if k ≤ 5 then return ([.set .pins (five level), .set .pindirs (five dirs)], { pins with setBase := BitVec.ofNat 5 base, setCount := 5, sidesetCount := 0 })
  else
    -- more than five pins don't fit into one `set`: the value comes from X, where all bits but five
    -- are equal
    let value : Nat → Option (List Op × MovOp) := fun v =>
      if v < 32 then some ([.set .x (five v)], .none)
      else if v / 32 = 2 ^ (k - 5) - 1 then some ([.set .x (five (2 ^ k - 1 - v))], .invert)
      else none
    -- `out` takes the top bits of the OSR when it shifts left, so there the value has to be upside
    -- down in X
    let turned := ((List.range k).map fun i => if dirs.testBit i then 2 ^ (k - 1 - i) else 0).sum
    let dirsFrom := if right then value dirs else if turned < 32 then some ([.set .x (five turned)], .reverse) else none
    match value level, dirsFrom with
    | some (a, o), some (b, o') => return (a ++ [.mov .pins o .x] ++ b ++ [.mov .osr o' .x, .out .pindirs (BitVec.ofNat 5 k), .out .null 0],
        { pins with outBase := BitVec.ofNat 5 base, outCount := BitVec.ofNat 6 k, sidesetCount := 0 })
    | _, _ =>
      -- or five bits of X are the highest five pins and one `set` is the lowest five, and what is in
      -- between stays low and an input
      if (List.range' 5 (k - 10)).any fun i => level.testBit i || (dirs.testBit i && base + i < 8) then
        throw "the output pins are too far apart: one in the middle has to begin high, or to be driven"
      else
      let top := fun (v : Nat) => five ((List.range 5).map fun j => if v.testBit (k - 1 - j) then 2 ^ j else 0).sum
      let ends := fun (v : Nat) (dst : OutDst) (low : SetDst) =>
        [Op.set .x (top v), .mov .osr .reverse .x] ++ (if right then [.out .null (BitVec.ofNat 5 (32 - k))] else []) ++
          [.out dst (BitVec.ofNat 5 k), .set low (five v)]
      -- the OSR has to be empty at the end, and when it shifts right it is already
      return (ends level .pins .pins ++ ends dirs .pindirs .pindirs ++ (if right then [] else [.out .null 0]),
        { pins with outBase := BitVec.ofNat 5 base, outCount := BitVec.ofNat 6 k, setBase := BitVec.ofNat 5 base, setCount := 5, sidesetCount := 0 })

/-- Programs for the drawing `d` with clock divider `div` and `j` cycles of the machine before the
first cell. `d.lead` has to be `1 + div * j`. From here on a clock is a cycle of the machine, which
is `div` clocks of the chip. -/
def plans (name : String) (d : Drawing) (div j : Nat) : Except String (List Plan) := do
  let n := d.width
  if d.unit % div ≠ 0 then throw "the divider has to divide the clocks of a cell"
  let u := d.unit / div
  -- the clock of an instruction whose effect is seen from the start of column `c` on, and the first
  -- clock in which column `c` is read
  let E := fun c => j + u * c
  let S := fun c => if c = 0 then (div + 1) / div else j + u * c + (div + 2) / div
  let outs := (d.lines.filter fun l => l.side != .hears).toArray.qsort (fun a b => a.pin < b.pin) |>.toList
  let ins := (d.lines.filter fun l => l.side == .hears).toArray.qsort (fun a b => a.pin < b.pin) |>.toList
  -- lines whose bits are all inverted are inverted at the pad
  let flipped := fun (l : Line) => l.cells.any Cell.isBit && l.cells.all fun x => match x with | .bit _ inv => inv | _ => true
  let cellsOf := fun (l : Line) => if flipped l then l.cells.map Cell.flip else l.cells
  -- lines that the chip lets go for a while, all together, are among the lines with payload bits
  let float := fun (l : Line) => l.side == .drives && l.cells.contains .float
  let data := outs.filter fun l => l.cells.any Cell.isBit || float l
  let ctl := outs.filter fun l => !(l.cells.any Cell.isBit || float l)
  if !neighbours (data.map (·.pin)) then throw "output lines with payload bits have to be on neighbouring pins"
  if (data.map (·.side)).eraseDups.length > 1 then throw "output lines with payload bits have to be of one kind"
  let k := data.length
  let dataChanges := changes n (data.map cellsOf)
  let lets := data.any float
  if dataChanges.any fun x => x.2.2.contains .float && !x.2.2.all (· = .float) then throw "data lines have to be let go together"
  let constOut := lets || dataChanges.any fun x => !(x.2.2.any Cell.isBit)
  -- the other output lines: one group by side-set, one by `set`
  let groups := (clusters (ctl.map (·.pin))).map fun ps => ctl.filter fun l => ps.contains l.pin
  let count := fun (g : List Line) => (changes n (g.map (·.cells))).length
  let groups := groups.toArray.qsort (fun a b => count a > count b) |>.toList
  if groups.length > (if constOut then 1 else 2) then throw "too many separate groups of control lines"
  let sideG := groups.headD []
  let setG := (groups.drop 1).headD []
  if groups.any fun g => (g.map (·.side)).eraseDups.length > 1 then throw "neighbouring control lines have to be of one kind"
  let sideN := sideG.length
  if sideN > 4 then throw "too many control lines on neighbouring pins"
  if k > 5 && constOut then throw "too many data lines"
  -- who starts
  let steps := fun (l : Line) => (List.range' 1 (n - 1)).filterMap fun c =>
    match Cell.steady? (l.cell (c - 1)), Cell.steady? (l.cell c) with
    | some a, some b => if a != b then some (c, b) else none
    | _, _ => none
  let firstIn := (ins.filterMap fun l => (steps l).head?.map (·.1)).min?
  let firstOut := ((dataChanges ++ changes n (sideG.map (·.cells)) ++ changes n (setG.map (·.cells))).map (·.2.1)).min?
  let device := match firstIn, firstOut with
    | some a, some b => decide (a < b)
    | some _, none => true
    | none, _ => false
  -- edges that are waited for
  let mut jobs : Array Job := #[]
  let mut waits : Array Nat := #[]
  for l in ins do
    let carries := l.cells.any Cell.isBit
    let es := if !carries then steps l else if device then (steps l).take 1 else []
    for (c, v) in es do
      if waits.contains (S c) then jobs := jobs.push { stmt := .wait v .gpio l.pin, lo := S c, hi := S c + u - 1, pref := S c + 1 }
      else
        waits := waits.push (S c)
        jobs := jobs.push { stmt := .wait v .gpio l.pin, lo := S c, hi := S c, pref := S c, waits := true }
  -- the first edge is one: the program sees the level before it, also when the frame before has just
  -- ended
  let edges := ins.flatMap fun l => (if !l.cells.any Cell.isBit then steps l else if device then (steps l).take 1 else []).map fun e => (e.1, l.pin, e.2)
  if let some (_, pin, v) := edges.foldl (fun b e => match b with | none => some e | some b => if e.1 < b.1 then some e else some b) none then
    let t := if v then 2 else if data.isEmpty && device then 0 else 1
    waits := waits.push t
    jobs := jobs.push { stmt := .wait (!v) .gpio pin, lo := t, hi := t, pref := t, waits := true }
  let after := fun (lo hi pref : Nat) => match (waits.toList.filter fun t => lo ≤ t && t < hi).max? with
    | some t => t + 1
    | none => pref
  -- payload bits that come in
  let sent := data.flatMap fun l => l.cells.filterMap fun x => match x with | .bit i _ => some i | _ => none
  let bitIns := ins.filter fun l => l.cells.any Cell.isBit
  if !neighbours (bitIns.map (·.pin)) then throw "input lines with payload bits have to be on neighbouring pins"
  let kin := bitIns.length
  let runs := bitIns.map fun l => (bitRuns n l.cells).filter fun r => !sent.contains r.1
  let runs := runs.map fun rs => rs.zipIdx.filterMap fun (r, i) =>
    -- a bit that comes twice is read once, upright if possible
    let twins := rs.zipIdx.filter fun x => x.1.1 = r.1
    let keep := (twins.find? fun x => !x.1.2.1).orElse fun _ => twins.head?
    if keep.map (·.2) == some i then some r else none
  if (runs.map (·.length)).eraseDups.length > 1 then throw "parallel input lines have to show their bits together"
  let mut inGroups : Array (List (Nat × Bool)) := #[]
  for e in List.range ((runs.headD []).length) do
    let g := runs.filterMap (·[e]?)
    let a := (g.map (·.2.2.1)).max?.getD 0
    let b := (g.map (·.2.2.2)).min?.getD 0
    let lo := S a
    let hi := S (b + 1) - 1
    jobs := jobs.push { stmt := .in_ .pins kin, lo, hi, pref := after lo hi ((lo + hi) / 2) }
    inGroups := inGroups.push (g.map fun r => (r.1, r.2.1))
  -- payload bits that go out
  let bitsOf := fun (cells : List Cell) => cells.map fun x => match x with | .bit i inv => (i, inv) | _ => (0, false)
  let dst : OutDst := if data.any (·.side == .pulls) then .pindirs else .pins
  let setDst : SetDst := if data.any (·.side == .pulls) then .pindirs else .pins
  let mut outGroups : Array (List (Nat × Bool)) := #[]
  let mut inX : Option (List Nat) := none
  let mut fetches : Array (Nat × Nat) := #[]
  let mut xUse := 0
  let bitChanges := dataChanges.filter fun x => x.2.2.any Cell.isBit
  let mut free := if data.any fun l => l.side == .drives && l.cell 0 = .float then some 0 else none
  for (a, b, cells) in dataChanges do
    let mut lo := E a
    let mut hi := E b
    let mut pref := after lo hi (if device then lo else hi)
    if lets then
      if cells.all (· = .float) then
        jobs := jobs.push { stmt := .set .pindirs 0, lo, hi, pref }
        free := some hi
        continue
      if let some t := free then
        -- the level is there before the line is driven again
        jobs := jobs.push { stmt := .set .pindirs (2 ^ k - 1), lo, hi, pref }
        free := none
        hi := lo - 1
        lo := t + 1
        pref := hi
    if cells.all Cell.isBit then
      let bits := bitsOf cells
      let ids := bits.map (·.1)
      let uses := (bitChanges.filter fun x => (bitsOf x.2.2).map (·.1) == ids).length
      if uses = 1 && bits.all (!·.2) then
        jobs := jobs.push { stmt := .out dst k, lo, hi, pref }
        outGroups := outGroups.push bits
      else
        if dst == .pindirs then throw "a bit is needed twice, or inverted, on an open drain line; the planner cannot do that yet"
        if (bits.map (·.2)).eraseDups.length > 1 then throw "bits and inverse bits change together"
        if inX != some ids then
          if outGroups.any fun g => g.map (·.1) == ids then throw "a bit is needed again after others"
          -- the bits are fetched into X between its last use and this one
          fetches := fetches.push (xUse, lo)
          outGroups := outGroups.push (bits.map fun b => (b.1, false))
          inX := some ids
        jobs := jobs.push { stmt := .mov .pins (if bits.all (·.2) then .invert else .none) .x, lo, hi, pref }
        xUse := hi
    else if cells.any Cell.isBit then throw "a payload bit and a constant begin together on two data lines"
    else jobs := jobs.push { stmt := .set setDst (valueOf cells), lo, hi, pref }
  for (a, b) in fetches do
    jobs := jobs.push { stmt := .out .x k, lo := a + 1, hi := b - 1, pref := b - 1 }
  for (a, b, cells) in changes n (setG.map (·.cells)) do
    let sd : SetDst := if setG.any (·.side == .pulls) then .pindirs else .pins
    jobs := jobs.push { stmt := .set sd (valueOf cells), lo := E a, hi := E b, pref := after (E a) (E b) (if device then E a else E b) }
  let needPull := !outGroups.isEmpty || !device
  if needPull then jobs := jobs.push { stmt := .pull false true, lo := 0, hi := 0, pref := 0 }
  if outGroups.size * k > 32 then throw "more than 32 payload bits go out; the planner cannot do that yet"
  if inGroups.size * kin > 32 then throw "more than 32 payload bits come in; the planner cannot do that yet"
  let busy := (changes n (sideG.map (·.cells))).filterMap fun (a, b, _) => if a = b then some (E b) else none
  let mut ev := (← place jobs busy).qsort fun a b => a.t < b.t
  -- side-set: at an instruction that is there anyway, or at a `nop`
  let mut sides : Array (Nat × Nat) := #[(0, valueOf (sideG.map fun l => match l.cell 0 with | .free => Cell.low | x => x))]
  for (a, b, cells) in changes n (sideG.map (·.cells)) do
    let lo := E a
    let hi := E b
    let cands := ev.filter fun e => lo ≤ e.t && e.t ≤ hi && !e.waits
    let t := if lo = hi then hi else match (if device then cands[0]? else cands.back?) with
      | some e => e.t
      | none => after lo hi (if device then lo else hi)
    if ev.any fun e => e.t = t && e.waits then throw s!"clock {t}: a control line has to change while the program waits"
    if !ev.any (·.t = t) then ev := (ev.push { t, stmt := .nop }).qsort fun a b => a.t < b.t
    sides := sides.push (t, valueOf cells)
  let sideAt := fun (t : Nat) => ((sides.filter (·.1 ≤ t)).back?.map (·.2)).getD 0
  let evs := ev
  let mut out : Array Event := #[]
  for i in [0:evs.size] do
    let e := evs[i]!
    let s := if e.waits then (if i = 0 then sideAt 0 else sideAt evs[i - 1]!.t) else sideAt e.t
    if e.waits && s != sideAt e.t then throw s!"clock {e.t}: a control line has to change while the program waits"
    out := out.push { e with side := s }
  -- a receiver that has all its bits stays out until the line is idle for good
  let till := (ins.filter fun l => device && l.cells.any Cell.isBit).map fun l =>
    S (((List.range n).reverse.takeWhile fun c => Cell.steady? (l.cell c) == Cell.steady? (l.cell 0)).getLast?.getD n)
  let style : Style := { maxDelay := 2 ^ (5 - sideN) - 1, sided := sideN > 0, xFree := inX.isNone }
  let progs ← programs out style (till.foldl max 0) outs.isEmpty
  -- if a line does not end as it began, the program must not start again before the drawing is over
  let turned := outs.any fun l => (l.cells.filter (· != .free)).getLast?.any fun x => x != (match l.cell 0 with | .free => Cell.low | y => y)
  let progs := progs ++ if device || !turned then [] else match programs out style (E n) false with | .ok l => l | .error _ => []
  let progs := progs.map fun (lines, wrapTarget) =>
    { name, sidesetCount := sideN, sidesetPindirs := sideG.any (·.side == .pulls), lines := lines.toList, wrapTarget : Program }
  for p in progs do if let .error e := assemble p then throw e
  -- the settings of the machine
  let pinBase := fun (g : List Line) => ((g.map (·.pin)).min?).getD 0
  let right := rising outGroups.toList
  let rightIn := rising inGroups.toList
  let nin := inGroups.size * kin
  let pins : PinCtrl :=
    { outBase := BitVec.ofNat 5 (pinBase data), outCount := BitVec.ofNat 6 k
      setBase := BitVec.ofNat 5 (if constOut then pinBase data else pinBase setG)
      setCount := BitVec.ofNat 3 (if constOut then k else setG.length)
      sidesetBase := BitVec.ofNat 5 (pinBase sideG), sidesetCount := BitVec.ofNat 3 sideN
      inBase := BitVec.ofNat 5 (pinBase bitIns) }
  let base := pinBase outs
  let span := ((outs.map (·.pin)).max?.getD 0) + 1 - base
  let mask := fun (p : Line → Bool) => (outs.filter p).map (fun l => 2 ^ l.pin) |>.sum
  let first := fun (l : Line) => match (cellsOf l).getD 0 .free with | .high | .float => true | _ => false
  if data.any fun l => Cell.isBit (l.cell 0) then throw "the first column cannot show a payload bit"
  let level := mask fun l => l.side == .drives && first l
  let dirs := mask fun l => if l.side == .drives then l.cell 0 != .float else first l
  let (init, initPins) ← startWith pins base span (level / 2 ^ base) (dirs / 2 ^ base) right
  return progs.map fun prog => {
    fw := { program := prog
            config := withWrap prog
              { clkdiv := BitVec.ofNat 16 div
                shift := { outShiftRight := right, inShiftRight := rightIn, autopush := nin > 0, pushThresh := BitVec.ofNat 5 nin }
                exec := { sidePindir := prog.sidesetPindirs }, pins }
            init := if outs.isEmpty then [] else init
            initPins := if outs.isEmpty then none else some initPins
            oeInv := BitVec.ofNat 8 (mask fun l => l.side == .pulls && !flipped l)
            outInv := BitVec.ofNat 15 (mask fun l => l.side == .drives && flipped l) }
    lead := d.lead
    tx := if outGroups.isEmpty then (if needPull then [wordText []] else []) else words outGroups.toList k right true
    rx := if inGroups.isEmpty then [] else words inGroups.toList kin rightIn false }

/-! ## When no program is found: play it

A drawing in which the chip only sends needs no program of its own. The host sends every level, the
payload bits among them, and one instruction, `out pins`, puts them on the pins at the right time.
This works for any drawing that has no more than 128 levels to send. -/

/-- The levels of some lines at the columns `skip`, `skip + step`, and so on up to the last change,
if every line can change at these columns only. A line is its first level and its changes, each with
the first and the last column in which it may come. -/
def samples (skip step : Nat) (rows : List (Cell × List (Nat × Nat × Cell))) : Option (List (List Cell)) := do
  let moves ← rows.mapM fun row => row.2.mapM fun (a, b, new) =>
    let m := (a - skip + step - 1) / step
    if a ≤ skip + m * step && skip + m * step ≤ b then some (m, new) else none
  let count := ((moves.flatten.map (·.1)).max?.getD 0) + 1
  return (List.range count).map fun m => (rows.zip moves).map fun (row, l) => ((l.filter (·.1 ≤ m)).getLast?.map (·.2)).getD row.1

/-- `c` cycles, the first of them with `stmt`. -/
def lasting (label : Option String) (stmt : Stmt) (c : Nat) : List Asm.Line :=
  let rest := (c - 1) / 32
  { label, stmt, delay := min (c - 1) 31 } :: (List.range rest).map fun i => { stmt := .nop, delay := min (c - 32 * (i + 1) - 1) 31 }

/-- The program that plays the drawing `d` with clock divider `div`. `d.lead` has to be 1. -/
def player (name : String) (d : Drawing) (div : Nat) : Except String (List Plan) := do
  let n := d.width
  if d.unit % div ≠ 0 then throw "the divider has to divide the clocks of a cell"
  let u := d.unit / div
  let outs := d.lines.filter (·.side != .hears)
  if !d.breaks.isEmpty || d.lines.any fun l => l.side == .hears && l.cells.any Cell.isBit then throw "the program has to look at its inputs"
  if (outs.map (·.side)).eraseDups.length ≠ 1 then throw "the lines are of two kinds"
  if outs.any fun l => l.side == .drives && l.cells.contains .float then throw "a line is let go for a while"
  let base := (outs.map (·.pin)).min?.getD 0
  let k := (outs.map (·.pin)).max?.getD 0 + 1 - base
  let rows := (List.range k).map fun i => match outs.find? (·.pin = base + i) with
    | some l => l.cells.map fun x => if x = .float then .high else x
    | none => []
  if rows.any fun row => row.any fun x => match x with | .bit i inv => inv && i ≥ 26 | _ => false then throw "a word cannot show the inverse of bits 26 to 31"
  let per := 32 / k
  let rows := rows.map fun row => (match row.headD .free with | .free => Cell.low | x => x, (changes n [row]).map fun (a, b, new) => (a, b, new.headD .low))
  if rows.any fun row => row.2.length > 4 * per then throw s!"the FIFO has room for {4 * per} levels of {k} lines"
  for step in (List.range' 1 n).reverse do
    for skip in List.range step do
      if let some s := samples skip step rows then
        let start := if skip = 0 then [] else lasting (some "start") .nop (skip * u)
        let dst : OutDst := if outs.any (·.side == .pulls) then .pindirs else .pins
        let lines := start ++ lasting (some "play") (.out dst k) (step * u)
        if s.length ≤ 4 * per && lines.length ≤ 32 then
          let char := fun (x : Cell) => match x with | .high | .float => '-' | .bit i inv => letter i inv | _ => '_'
          let last := s.getLastD []
          let tx := (List.range ((s.length + per - 1) / per)).map fun w =>
            String.ofList ((List.range 32).reverse.map fun p => if p < per * k then char ((s.getD (w * per + p / k) last).getD (p % k) .low) else '_')
          let prog : Program := { name, sidesetCount := 0, sidesetPindirs := false, lines, wrapTarget := some "play" }
          let mask := fun (p : Line → Bool) => (outs.filter p).map (fun l => 2 ^ (l.pin - base)) |>.sum
          let first := fun (l : Line) => match l.cell 0 with | .high | .float => true | _ => false
          let level := mask fun l => l.side == .drives && first l
          let dirs := mask fun l => l.side == .drives || first l
          let pins : PinCtrl := { outBase := BitVec.ofNat 5 base, outCount := BitVec.ofNat 6 k, setBase := 0, setCount := 0, sidesetBase := 0, sidesetCount := 0, inBase := 0 }
          let (init, initPins) ← startWith pins base k level dirs true
          return [{
            fw := { program := prog
                    config := withWrap prog
                      { clkdiv := BitVec.ofNat 16 div
                        shift := { outShiftRight := true, inShiftRight := false, autopull := true, pullThresh := BitVec.ofNat 5 (per * k) }
                        exec := {}, pins }
                    init, initPins := some initPins
                    oeInv := BitVec.ofNat 8 ((outs.filter (·.side == .pulls)).map fun l => 2 ^ l.pin).sum
                    entry := if skip = 0 then none else some "start" }
            lead := d.lead, tx, rx := [], plays := true }]
  throw s!"the FIFO has room for {4 * per} levels of {k} lines"

end Wave.Synth
