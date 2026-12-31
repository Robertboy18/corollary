import Wave.Again
import Wave.Text

/-!
# Parsing a waveform file

`read` parses the original text into one `Page` per drawing. A `Choice` fills in the gaps, and
`Page.piece` gives the drawing and its words. `Says` refers to what Lean parsed, so a mistake
in the program search can’t quietly change the statement we prove.

A file has one line for each pin, and words are separated by blanks. What comes after a `#` is a
comment.

* `out PIN NAME CELLS` is a pin that the chip drives, `pull PIN NAME CELLS` one that it pulls low
  and lets go, and `in PIN NAME CELLS` one whose level comes from outside. `Wave.Text` has the
  characters of the cells. All lines have the same number of cells and the same break marks.
* `cell N`: a cell lasts `N` clocks, or 4 if there's no such line.
* `lead N`: the first cell lasts `N` clocks longer.
* `send WORD` and `get WORD`: a word that the host has written when the picture begins, and one that
  it has received when it's over, in this order, with 32 characters each.
* `picture NAME` begins the next picture of a file with several. What comes before the first of
  these lines holds for all.
-/

namespace Wave

/-! ## What a file says -/

/-- A line of a picture: who acts on which pin, what it is called, and its cells with the break
marks. -/
structure Page.Row where
  side : Side
  pin : Nat
  name : List Char
  cells : List Char
  deriving DecidableEq

/-- A picture as its file has it. -/
structure Page where
  name : List Char := []
  unit : Nat := 4
  lead : Option Nat := none
  send : List (List Char) := []
  get : List (List Char) := []
  rows : List Page.Row := []
  deriving DecidableEq

/-- The pieces of a text between the characters for which `p` holds. `w` is what has been read of
the next piece, its last character first. -/
def pieces (p : Char → Bool) (w : List Char) : List Char → List (List Char)
  | [] => [w.reverse]
  | c :: cs => if p c then w.reverse :: pieces p [] cs else pieces p (c :: w) cs

/-- The words of a line, without the comment. -/
def Page.split (l : List Char) : List (List Char) := (pieces (·.isWhitespace) [] (l.takeWhile (· ≠ '#'))).filter (· ≠ [])

/-- A number in decimal digits. -/
def number (w : List Char) : Option Nat :=
  if w ≠ [] ∧ w.all (·.isDigit) then some (w.foldl (fun n c => 10 * n + (c.toNat - 48)) 0) else none

/-- A level that a word can have in one bit: high, low, a bit of the payload or its inverse. -/
def isLevel (c : Char) : Bool := decide (c = '-' ∨ c = '_') || c.isAlpha || decide ('0' ≤ c ∧ c ≤ '5')

/-- A word for a FIFO. -/
def isWord (w : List Char) : Bool := decide (w.length = 32) && w.all isLevel

/-- The pins that can have a line of this kind. -/
def Side.can : Side → Nat → Bool
  | .drives, p => decide (p < 15)
  | .pulls, p => decide (p < 8)
  | .hears, p => decide (p < 8 ∨ 15 ≤ p ∧ p < 20)

/-- One more line for a pin. -/
def Page.row (p : Page) (r : Page.Row) : Except String Page :=
  if !r.side.can r.pin then .error "outputs are pins 0 to 14, open drain lines pins 0 to 7, and inputs pins 0 to 7 and 15 to 19"
  else if r.cells = [] ∨ !r.cells.all fun c => isLevel c || decide (c = '.' ∨ c = '?' ∨ c = ':') then .error "a cell is one of - _ . ? : or a letter or a digit from 0 to 5"
  else if r.cells.head? = some ':' then .error "a break mark comes after a cell"
  else if p.rows.any fun q => decide (q.pin = r.pin ∧ (q.side = .hears ↔ r.side = .hears)) then .error "a pin has one line for each direction"
  else if p.rows.any fun q => decide (q.cells.length ≠ r.cells.length) then .error "the lines have different lengths"
  else if p.rows.any fun q => decide (marks 0 q.cells ≠ marks 0 r.cells) then .error "a break mark goes through all lines"
  else .ok { p with rows := p.rows ++ [r] }

/-- The page with one more line of the file, given by its words. -/
def Page.line (p : Page) : List (List Char) → Except String Page
  | [] => .ok p
  | [key, w] =>
      if key = "cell".toList then match number w with
        | some n => if n = 0 then .error "a cell lasts at least one clock" else .ok { p with unit := n }
        | none => .error "how many clocks?"
      else if key = "lead".toList then match number w with
        | some n => .ok { p with lead := some n }
        | none => .error "how many clocks?"
      else if key = "send".toList then if isWord w then .ok { p with send := p.send ++ [w] } else .error "a word has 32 characters: - _ letters and digits from 0 to 5"
      else if key = "get".toList then if isWord w then .ok { p with get := p.get ++ [w] } else .error "a word has 32 characters: - _ letters and digits from 0 to 5"
      else .error "two words are for cell, lead, send, get and picture"
  | kind :: pin :: name :: cells => match number pin with
      | none => .error "the second word is the number of a pin"
      | some n =>
          if kind = "out".toList then p.row ⟨.drives, n, name, cells.flatten⟩
          else if kind = "pull".toList then p.row ⟨.pulls, n, name, cells.flatten⟩
          else if kind = "in".toList then p.row ⟨.hears, n, name, cells.flatten⟩
          else .error "a line for a pin begins with out, pull or in"
  | _ => .error "what is this line?"

/-- The pages of a file, from its line `i` on. `p` is the page that is being read and `done` are
those before it, the last one first. `head` is what comes before the first line `picture NAME`, once
there has been one. -/
def readLines (head : Option Page) (done : List Page) (p : Page) (i : Nat) : List (List Char) → Except String (List Page)
  | [] => if (p :: done).any fun q => decide (q.rows = []) then .error "a picture without lines" else .ok (p :: done).reverse
  | l :: ls => match Page.split l with
      | [key, name] =>
          if key = "picture".toList then match head with
            | none => readLines (some p) [] { p with name } (i + 1) ls
            | some h => readLines head (p :: done) { h with name } (i + 1) ls
          else match p.line [key, name] with
            | .ok p => readLines head done p (i + 1) ls
            | .error e => .error s!"line {i}: {e}"
      | ws => match p.line ws with
            | .ok p => readLines head done p (i + 1) ls
            | .error e => .error s!"line {i}: {e}"

/-- The pages of a file with the characters `text`. -/
def readChars (text : List Char) : Except String (List Page) := readLines none [] {} 1 (pieces (· = '\n') [] text)

/-- **What the file `text` says.** -/
def read (text : String) : Except String (List Page) := readChars text.toList

/-! ## What it leaves open -/

/-- What a file may leave open: the clocks that the first cell lasts longer, the words that the host
has written when the picture begins, and those that it has received when it is over. -/
structure Choice where
  lead : Nat
  tx : List (List Char) := []
  rx : List (List Char) := []

/-- The bit of the payload that a character stands for, or its inverse. -/
def bitOf (c : Char) : Option Nat :=
  match Cell.ofChar c with
  | .bit i _ => some i
  | _ => none

/-- The payload bits on the lines that come from outside (`true`), or on the others. -/
def Page.bits (p : Page) (outside : Bool) : List Nat :=
  p.rows.flatMap fun r => if decide (r.side = .hears) = outside then r.cells.filterMap bitOf else []

/-- **The choice is one that the page allows.** Where the page has `lead`, `send` or `get`, the
choice is what they say. Without `send` the host sends no payload bit but those that the chip has to
show, so a bit that comes from outside is not in its words. Without `get` every payload bit that
comes from outside is in a word that the host receives. -/
def Page.allows (p : Page) (c : Choice) : Bool :=
  p.lead.all (fun n => decide (n = c.lead)) && c.tx.all isWord && c.rx.all isWord &&
  (if p.send = [] then c.tx.all fun w => (w.filterMap bitOf).all fun i => (p.bits false).contains i else decide (c.tx = p.send)) &&
  (if p.get = [] then (p.bits true).all fun i => c.rx.any fun w => (w.filterMap bitOf).contains i else decide (c.rx = p.get))

/-- The drawing on the page, with the words of the choice. -/
def Page.piece (p : Page) (c : Choice) : Piece where
  d := .ofChars p.unit c.lead (p.rows.map fun r => (r.side, r.pin, r.cells))
  tx := c.tx.map .ofChars
  rx := c.rx.map .ofChars

/-! ## Theorems about a file -/

/-- **`Q` holds for the pictures of the file `text`.** The pictures are what `read` finds in the
text, and `cs` has a choice for each of them that the text allows. -/
def Says (text : String) (cs : List Choice) (Q : List Piece → Prop) : Prop :=
  ∃ ps, read text = .ok ps ∧ ps.length = cs.length ∧ (∀ x ∈ ps.zip cs, x.1.allows x.2 = true) ∧ Q (ps.zipWith Page.piece cs)

/-- The file says what is on the pages `ps`, and it allows the choices `cs`: the check, on the
characters `l` of the text. -/
def agree (l : List Char) (ps : List Page) (cs : List Choice) : Bool :=
  (match readChars l with
    | .ok qs => decide (qs = ps)
    | .error _ => false) && decide (ps.length = cs.length) && (ps.zip cs).all fun x => x.1.allows x.2

/-- The file says what is on the pages `ps`, and it allows the choices `cs`. The kernel takes a text
apart much faster as `String.ofList` of its characters than with `String.toList`. -/
def Reads (text : String) (ps : List Page) (cs : List Choice) : Prop := ∃ l, text = String.ofList l ∧ agree l ps cs = true

/-- What holds for the pages holds for the file. -/
theorem Reads.says {text : String} {ps : List Page} {cs : List Choice} (h : Reads text ps cs) {Q : List Piece → Prop} (hQ : Q (ps.zipWith Page.piece cs)) : Says text cs Q := by
  obtain ⟨l, rfl, ha⟩ := h
  simp only [agree, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ha
  obtain ⟨⟨h1, h2⟩, h3⟩ := ha
  refine ⟨ps, ?_, h2, h3, hQ⟩
  rw [read, String.toList_ofList]
  split at h1
  · rename_i qs h4
    rw [h4, of_decide_eq_true h1]
  · exact absurd h1 (by simp)

/-- What holds for the one picture of a file holds for the file. -/
theorem Reads.one {text : String} {p : Page} {c : Choice} (h : Reads text [p] [c]) {Q : Piece → Prop} (hQ : Q (p.piece c)) : Says text [c] fun l => ∀ x ∈ l, Q x :=
  h.says fun x hx => by rw [List.mem_singleton.mp hx]; exact hQ

/-- Two statements about one file hold together, because `read` finds the same pictures for both. -/
theorem Says.and {text : String} {cs : List Choice} {Q R : List Piece → Prop} (h : Says text cs Q) (h' : Says text cs R) : Says text cs fun l => Q l ∧ R l := by
  obtain ⟨ps, h1, h2, h3, h4⟩ := h
  obtain ⟨ps', h1', -, -, h4'⟩ := h'
  obtain rfl : ps = ps' := Except.ok.inj (h1.symm.trans h1')
  exact ⟨ps, h1, h2, h3, h4, h4'⟩

/-! ## Examples -/

set_option maxRecDepth 10000

example : Reads "# a bit and its inverse\ncell 8\nout  1 tx   -:-a\npull 2 led  -:_A  # the first cell has any length\n"
    [{ unit := 8, rows := [⟨.drives, 1, ['t', 'x'], ['-', ':', '-', 'a']⟩, ⟨.pulls, 2, ['l', 'e', 'd'], ['-', ':', '_', 'A']⟩] }] [⟨1, ["_______________________________a".toList], []⟩] :=
  ⟨_, rfl, by decide +kernel⟩

/-- A word in the file is binding: the host may not send the same bit in another place. -/
example : ({ send := ["_______________________________a".toList] } : Page).allows ⟨1, ["a_______________________________".toList], []⟩ = false := by decide +kernel

end Wave
