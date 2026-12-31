import Corollary.ISA

/-!
# Assembling a program

Programs for the chip are written here as lists of lines, close to what you would write for the
RP2040's own assembler (pioasm), so that existing PIO programs carry over almost line by line.
`assemble` finds the labels, packs each line into 16 bits and complains if something doesn't fit.
`listing` prints the result next to its addresses.

`side` and `delay` share five bits of each instruction. How they are packed depends on how many
side-set pins the program declares, and `splitDs` in `Corollary.SM` takes them apart the same way.
-/

namespace Corollary.Asm

/-- One instruction as the programmer writes it, with the name of a label where the hardware has an
address. -/
inductive Stmt where
  | jmp (cond : JmpCond) (target : String)
  | wait (pol : Bool) (src : WaitSrc) (idx : Nat)
  | in_ (src : InSrc) (count : Nat)
  | out (dst : OutDst) (count : Nat)
  | push (ifFull block : Bool)
  | pull (ifEmpty block : Bool)
  | mov (dst : MovDst) (op : MovOp) (src : MovSrc)
  | irq (clear wait : Bool) (idx : Nat) (rel : Bool)
  | set (dst : SetDst) (data : Nat)
  | nop
  deriving Repr

/-- One line of a program: a label if there is one, the instruction, and its side-set and delay. -/
structure Line where
  /-- A name for this line, for jumps. -/
  label : Option String := none
  /-- The instruction. -/
  stmt : Stmt
  /-- The values for the side-set pins. `none` means that the line has none: with optional side-set
  the pins stay as they are, and otherwise they are written with zero. -/
  side : Option Nat := none
  /-- Extra cycles to wait after the instruction. -/
  delay : Nat := 0
  deriving Repr

/-- A whole program, with what pioasm calls its directives. -/
structure Program where
  /-- The program's name, also in error messages. -/
  name : String
  /-- How many side-set pins there are, 0..5. -/
  sidesetCount : Nat := 0
  /-- Side-set is optional: bit 12 of an instruction says whether it has one. -/
  sidesetOpt : Bool := false
  /-- Side-set writes pin directions. -/
  sidesetPindirs : Bool := false
  /-- The program itself. -/
  lines : List Line
  /-- The label where the program goes on after `wrap`, or the first line if there is none. -/
  wrapTarget : Option String := none
  /-- The label of the last line before the program wraps around, or the last line if there is none. -/
  wrap : Option String := none
  deriving Repr

/-- The five-bit field for a number of bits, in which 32 is written as 0. -/
def countField (n : Nat) : BitVec 5 := if n = 32 then 0 else BitVec.ofNat 5 n

/-- The address of a label: the number of its line. -/
def labelAddr (p : Program) (l : String) : Option Nat :=
  (p.lines.findIdx? fun ln => ln.label = some l)

/-- Packs a side-set value and a delay into the five-bit field, the way `splitDs` takes it apart. -/
def packDs (p : Program) (side : Option Nat) (delay : Nat) : BitVec 5 :=
  let sideBits := min p.sidesetCount 5
  let total := if p.sidesetOpt then 4 else 5
  let delayBits := total - sideBits
  let sideVal := (side.getD 0) % 2 ^ sideBits
  let en := if p.sidesetOpt then (if side.isSome then 1 else 0) else 0
  BitVec.ofNat 5 ((en <<< 4) ||| (sideVal <<< delayBits) ||| (delay % 2 ^ delayBits))

/-- One instruction with its labels turned into addresses, or a message that says which number is
out of range. -/
def assembleStmt (p : Program) : Stmt → Except String Op
  | .jmp cond target =>
      match labelAddr p target with
      | some a => .ok (.jmp cond (BitVec.ofNat 5 a))
      | none => .error s!"unknown label {target}"
  | .wait pol src idx =>
      if idx < 32 then .ok (.wait pol src (BitVec.ofNat 5 idx))
      else .error "WAIT index must be in 0..31"
  | .in_ src n =>
      if 1 ≤ n ∧ n ≤ 32 then .ok (.in_ src (countField n))
      else .error "IN count must be in 1..32"
  | .out dst n =>
      if 1 ≤ n ∧ n ≤ 32 then .ok (.out dst (countField n))
      else .error "OUT count must be in 1..32"
  | .push f b => .ok (.push f b 0)
  | .pull e b => .ok (.pull e b 0)
  | .mov d o s => .ok (.mov d o s)
  | .irq c w idx rel =>
      if idx < 8 then .ok (.irq false c w (BitVec.ofNat 5 ((if rel then 16 else 0) + idx)))
      else .error "IRQ index must be in 0..7"
  | .set d data =>
      if data < 32 then .ok (.set d (BitVec.ofNat 5 data))
      else .error "SET data must be in 0..31"
  | .nop => .ok (.mov .y .none .y)

/-- The words of a whole program, or a message that says what is wrong with it: it's empty or longer
than the memory, a label is missing or there twice, or a delay or side-set value doesn't fit. -/
def assemble (p : Program) : Except String (List (BitVec 16)) := do
  if p.lines.isEmpty then throw s!"program {p.name} is empty"
  if p.lines.length > imemSizeLimit then throw s!"program {p.name} has {p.lines.length} lines"
  let total := if p.sidesetOpt then 4 else 5
  if p.sidesetCount > total then throw "side-set width exceeds the instruction field"
  let labels := p.lines.filterMap (·.label)
  if labels.eraseDups.length ≠ labels.length then throw "duplicate label"
  for label in [p.wrapTarget, p.wrap].filterMap id do
    if (labelAddr p label).isNone then throw s!"unknown wrap label {label}"
  p.lines.mapM fun ln => do
    if ln.delay ≥ 2 ^ (total - p.sidesetCount) then throw "delay exceeds the instruction field"
    if let some side := ln.side then
      if p.sidesetCount = 0 ∨ side ≥ 2 ^ p.sidesetCount then
        throw "side-set value exceeds the declared width"
    let op ← assembleStmt p ln.stmt
    pure (encode { ds := packDs p ln.side ln.delay, op })
where imemSizeLimit : Nat := 32

/-- The first and the last address of the part that repeats. -/
def wrapBounds (p : Program) : Nat × Nat :=
  let bottom := (p.wrapTarget.bind (labelAddr p)).getD 0
  let top := (p.wrap.bind (labelAddr p)).getD (p.lines.length - 1)
  (bottom, top)

/-! ## Printing a program

`text` writes each piece in the syntax of pioasm. -/

/-- A jump condition in pioasm's syntax. -/
def JmpCond.text : JmpCond → String
  | .always => "" | .notX => "!x" | .decX => "x--" | .notY => "!y"
  | .decY => "y--" | .xNeY => "x!=y" | .pin => "pin" | .notOsre => "!osre"

/-- An `in` source in pioasm's syntax. -/
def InSrc.text : InSrc → String
  | .pins => "pins" | .x => "x" | .y => "y" | .null => "null"
  | .reserved4 => "?4" | .reserved5 => "?5" | .isr => "isr" | .osr => "osr"

/-- An `out` destination in pioasm's syntax. -/
def OutDst.text : OutDst → String
  | .pins => "pins" | .x => "x" | .y => "y" | .null => "null"
  | .pindirs => "pindirs" | .pc => "pc" | .isr => "isr" | .exec => "exec"

/-- A `mov` destination in pioasm's syntax. `crc` is ours. -/
def MovDst.text : MovDst → String
  | .pins => "pins" | .x => "x" | .y => "y" | .crc => "crc"
  | .exec => "exec" | .pc => "pc" | .isr => "isr" | .osr => "osr"

/-- A `mov` source in pioasm's syntax. `crc` is ours. -/
def MovSrc.text : MovSrc → String
  | .pins => "pins" | .x => "x" | .y => "y" | .null => "null"
  | .crc => "crc" | .status => "status" | .isr => "isr" | .osr => "osr"

/-- A `mov` operation in pioasm's syntax. -/
def MovOp.text : MovOp → String
  | .none => "" | .invert => "!" | .reverse => "::" | .reserved3 => "?"

/-- A `set` destination in pioasm's syntax. -/
def SetDst.text : SetDst → String
  | .pins => "pins" | .x => "x" | .y => "y" | .pindirs => "pindirs" | _ => "?"

/-- A `wait` source in pioasm's syntax. -/
def WaitSrc.text : WaitSrc → String
  | .gpio => "gpio" | .pin => "pin" | .irq => "irq" | .reserved3 => "?"

/-- An instruction in pioasm's syntax. -/
def Stmt.text : Stmt → String
  | .jmp c t => (s!"jmp {JmpCond.text c} {t}").replace "  " " "
  | .wait pol src idx => s!"wait {if pol then 1 else 0} {WaitSrc.text src} {idx}"
  | .in_ src n => s!"in {InSrc.text src}, {n}"
  | .out dst n => s!"out {OutDst.text dst}, {n}"
  | .push f b => s!"push{if f then " iffull" else ""}{if b then "" else " noblock"}"
  | .pull e b => s!"pull{if e then " ifempty" else ""}{if b then "" else " noblock"}"
  | .mov d o s => s!"mov {MovDst.text d}, {MovOp.text o}{MovSrc.text s}"
  | .irq c w idx rel =>
      s!"irq{if c then " clear" else ""}{if w then " wait" else ""} {idx}{if rel then " rel" else ""}"
  | .set d data => s!"set {SetDst.text d}, {data}"
  | .nop => "nop"

/-- A 16-bit word as four hexadecimal digits. -/
def hex4 (w : BitVec 16) : String :=
  let s := String.ofList (Nat.toDigits 16 w.toNat)
  "".pushn '0' (4 - s.length) ++ s

/-- The program for a reader: one line per instruction with its address, its word and its text.
These are the `.lst` files in `firmware/`. -/
def listing (p : Program) (words : List (BitVec 16)) : String :=
  let rows := (p.lines.zip words).zipIdx.map fun ((ln, w), a) =>
    let lbl := match ln.label with | some l => s!"{l}:" | none => ""
    let side := match ln.side with | some v => s!" side {v}" | none => ""
    let dly := if ln.delay > 0 then s!" [{ln.delay}]" else ""
    let addr := (if a < 10 then "0" else "") ++ toString a
    s!"{addr} {hex4 w}  {lbl.pushn ' ' (12 - min 12 lbl.length)}{ln.stmt.text}{side}{dly}"
  String.intercalate "\n" rows

end Corollary.Asm
