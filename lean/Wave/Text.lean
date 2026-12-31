import Wave.Check

/-!
# Writing a waveform as text

In a text a line of a drawing is a string with one character per cell:

* `-` is high, `_` is low, and `.` marks an undriven pin.
* `?` is anything. Nothing is demanded of an output, and an input may have any level, and a new one
  on every clock.
* `a` to `z` are bits 0 to 25 of the payload and `0` to `5` are bits 26 to 31. `A` to `Z` are the
  inverses of bits 0 to 25.
* `:` isn't a cell but a break mark. The column before it lasts any number of clocks longer.

A word for a FIFO is a string of the same characters, most significant bit first.
-/

namespace Wave

/-- The cell that a character stands for. -/
def Cell.ofChar (c : Char) : Cell :=
  if c = '-' then .high
  else if c = '_' then .low
  else if c = '.' then .float
  else if 97 ≤ c.toNat ∧ c.toNat ≤ 122 then .bit (c.toNat - 97) false
  else if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then .bit (c.toNat - 65) true
  else if 48 ≤ c.toNat ∧ c.toNat ≤ 53 then .bit (c.toNat - 48 + 26) false
  else .free

/-- The columns before the break marks. `n` cells come before the characters. -/
def marks : Nat → List Char → List Nat
  | _, [] => []
  | n, c :: cs => if c = ':' then (n - 1) :: marks n cs else marks (n + 1) cs

/-- The drawing with the lines `lines`, each a pin with its side and its characters. The width and
the break marks are those of the first line. -/
def Drawing.ofChars (unit lead : Nat) (lines : List (Side × Nat × List Char)) : Drawing :=
  let first := (lines.head?.map fun l => l.2.2).getD []
  { unit, lead, width := (first.filter (· ≠ ':')).length, breaks := marks 0 first
    lines := lines.map fun l => ⟨l.2.1, l.1, (l.2.2.filter (· ≠ ':')).map Cell.ofChar⟩ }

/-- The drawing with the lines `lines`, each a pin with its side and its text. -/
def Drawing.ofText (unit lead : Nat) (lines : List (Side × Nat × String)) : Drawing :=
  .ofChars unit lead (lines.map fun l => (l.1, l.2.1, l.2.2.toList))

/-- The word written with the characters `l`, most significant bit first. -/
def Level.ofChars (l : List Char) (i : Nat) : Level :=
  match Cell.ofChar (l.getD (l.length - 1 - i) '_') with
  | .high => .const true
  | .bit i inv => .bit i inv
  | _ => .const false

/-- The word written as `s`, most significant bit first. -/
def Level.ofText (s : String) : Nat → Level := .ofChars s.toList

end Wave
