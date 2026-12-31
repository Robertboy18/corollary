import Wave.Clocks
import Corollary.Axioms.Check

/-!
# lin_header, both ends

Written by `lake exe draw link` for the picture in `../../../tools/draw/pictures/lin_header.txt`, 8 clocks per cell and 1 more for the first:

```
  out  1  lin    --_____________-_-_-_-_-_-_abcdefgh----
```

Lean reads that file itself (`source`), and the theorem is about what `Wave.read` finds in it.

One program does what the picture shows, the other one listens to it.  `arrives` joins two copies of the Verilog by these wires: whatever one host sends, the
other host finds it.  `arrives_apart` says that for two chips with a clock of their own, if these differ by at most 1.1 %.
-/

open Corollary Corollary.Asm Corollary.Programs Corollary.Lanes Corollary.Proofs Rtl.Chip Wave

namespace Drawn.lin_header

set_option maxRecDepth 100000

/-- The picture file. -/
def source : String := include_str "../../../tools/draw/pictures/lin_header.txt"

/-- What it says, cell by cell. -/
def page : Page :=
  { unit := 8
    rows := [
      ⟨.drives, 1, ['l', 'i', 'n'], ['-', '-', '_', '_', '_', '_', '_', '_', '_', '_', '_', '_', '_', '_', '_', '-', '_', '-', '_', '-', '_', '-', '_', '-', '_', '-', '_', 'a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', '-', '-', '-', '-']⟩] }

/-- What it leaves open for the sender: the clocks that the first cell lasts longer and the word that its host sends, most significant bit first. -/
def choice : Choice :=
  { lead := 1, tx := ["________________________hgfedcba".toList], rx := [] }

/-- The word that the other host finds at the end, most significant bit first. -/
def received : List (Nat → Level) := [.ofText "hgfedcba________________________"]

/-- The page is what the file says, and the file allows the choice. -/
theorem reads : Reads source [page] [choice] := ⟨_, rfl, by decide +kernel⟩

namespace Sender

/-- The program and what the host sets up for it. -/
def image : Firmware :=
  { program :=
      { name := "lin_header", sidesetCount := 0, sidesetPindirs := false
        lines :=
        [ { stmt := .pull false true, delay := 15 }
        , { stmt := .set (Corollary.SetDst.pins) 0 }
        , { stmt := .set (Corollary.SetDst.y) 5, delay := 31 }
        , { stmt := .set (Corollary.SetDst.x) 1 }
        , { label := some "wait4", stmt := .jmp (Corollary.JmpCond.decX) "wait4", delay := 31 }
        , { label := some "loop5", stmt := .nop, delay := 5 }
        , { stmt := .set (Corollary.SetDst.pins) 1, delay := 7 }
        , { stmt := .set (Corollary.SetDst.pins) 0 }
        , { stmt := .jmp (Corollary.JmpCond.decY) "loop5" }
        , { stmt := .set (Corollary.SetDst.y) 7, delay := 5 }
        , { label := some "loop10", stmt := .out (Corollary.OutDst.pins) 1, delay := 6 }
        , { stmt := .jmp (Corollary.JmpCond.decY) "loop10" }
        , { stmt := .set (Corollary.SetDst.pins) 1 } ] }
    config :=
      { clkdiv := 0x0001#16
        exec := { wrapBottom := 0x00#5, wrapTop := 0x0c#5, jmpPin := 0x00#5, sideEn := false, sidePindir := false, statusSel := false, statusN := 0x0#3 }
        shift := { autopush := false, autopull := false, inShiftRight := true, outShiftRight := true, pushThresh := 0x00#5, pullThresh := 0x00#5, crcIn := false, crcOut := false, crcRight := false }
        pins := { outBase := 0x01#5, setBase := 0x01#5, sidesetBase := 0x00#5, inBase := 0x00#5, outCount := 0x01#6, setCount := 0x1#3, sidesetCount := 0x0#3 } }
    init := [Corollary.Op.set (Corollary.SetDst.pins) 0x01#5, Corollary.Op.set (Corollary.SetDst.pindirs) 0x01#5]
    initPins := some { outBase := 0x01#5, setBase := 0x01#5, sidesetBase := 0x00#5, inBase := 0x00#5, outCount := 0x01#6, setCount := 0x5#3, sidesetCount := 0x0#3 }
    oeInv := 0x00#8, outInv := 0x0000#15 }

theorem loads : Boots (loadW 0 image) (loaded 0 image) := ⟨by decide +kernel, by decide +kernel⟩

theorem meets : (page.piece choice).d.check 8 (switched (loaded 0 image) 1) ((page.piece choice).tx.map fun f => (0, f)) [] = true := by decide +kernel

end Sender

namespace Listener

/-- The program and what the host sets up for it. -/
def image : Firmware :=
  { program :=
      { name := "lin_header_heard", sidesetCount := 0, sidesetPindirs := false
        lines :=
        [ { stmt := .wait true (Corollary.WaitSrc.gpio) 1 }
        , { stmt := .wait false (Corollary.WaitSrc.gpio) 1 }
        , { stmt := .set (Corollary.SetDst.y) 7, delay := 31 }
        , { stmt := .set (Corollary.SetDst.x) 4, delay := 9 }
        , { label := some "wait4", stmt := .jmp (Corollary.JmpCond.decX) "wait4", delay := 31 }
        , { label := some "loop3", stmt := .in_ (Corollary.InSrc.pins) 1, delay := 6 }
        , { stmt := .jmp (Corollary.JmpCond.decY) "loop3" } ] }
    config :=
      { clkdiv := 0x0001#16
        exec := { wrapBottom := 0x00#5, wrapTop := 0x06#5, jmpPin := 0x00#5, sideEn := false, sidePindir := false, statusSel := false, statusN := 0x0#3 }
        shift := { autopush := true, autopull := false, inShiftRight := true, outShiftRight := true, pushThresh := 0x08#5, pullThresh := 0x00#5, crcIn := false, crcOut := false, crcRight := false }
        pins := { outBase := 0x00#5, setBase := 0x00#5, sidesetBase := 0x00#5, inBase := 0x01#5, outCount := 0x00#6, setCount := 0x0#3, sidesetCount := 0x0#3 } }
    init := []
    initPins := none
    oeInv := 0x00#8, outInv := 0x0000#15 }

theorem loads : Boots (loadW 0 image) (loaded 0 image) := ⟨by decide +kernel, by decide +kernel⟩

theorem meets : ((page.piece choice).d.heard 1).check 8 (switched (loaded 0 image) 1) [] [(0, received)] = true := by decide +kernel

theorem meets_apart : ((page.piece choice).d.heardApart 1 989 1011 1000).check 8 (switched (loaded 0 image) 1) [] [(0, received)] = true := by decide +kernel

end Listener

/-- Two chips on the wires of the picture, each wire with a pull-up, and one clock for both.  The listener is switched on, and the sender in the same clock or later; until then the wires have the
levels of the first column.  Then for every payload the word in the listener's RX FIFO, when the picture is over, has every bit where `received` has its letter, and every bit that the sender's host has sent is in it.
`Piece.Arrives` says it in full. -/
theorem arrives : Says source [choice] fun l => ∀ x ∈ l, x.Arrives (loadW 0 Sender.image) (loadW 0 Listener.image) 1 received :=
  reads.one (Piece.arrives Sender.loads Listener.loads (by decide +kernel) Sender.meets Listener.meets)

/-- The same for two chips with a clock of their own.  In every stretch of the run the sender does 98.9 to 101.1 % as many clocks as the listener, give or take one, and this may change on
the way.  The listener is switched on at least one clock before the sender, and when the sender is switched on it has not come to the first edge of the picture yet.  `Piece.ArrivesApart` says it in full. -/
theorem arrives_apart : Says source [choice] fun l => ∀ x ∈ l, x.ArrivesApart (loadW 0 Sender.image) (loadW 0 Listener.image) 1 989 1011 1000 received :=
  reads.one (Piece.arrives_apart Sender.loads Listener.loads (by decide +kernel) Sender.meets Listener.meets_apart)

run_cmd Corollary.Axioms.check `Wave [``arrives, ``arrives_apart] [`Rtl]

end Drawn.lin_header
