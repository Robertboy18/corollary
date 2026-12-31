import Wave.Meets
import Corollary.Axioms.Check

/-!
# lin_header

Written by `lake exe draw` for the picture in `../../../tools/draw/pictures/lin_header.txt`, 8 clocks per cell and 1 more for the first:

```
  out  1  lin    --_____________-_-_-_-_-_-_abcdefgh----
```

Lean reads that file itself (`source`), and the theorems are about what `Wave.read` finds in it.  This file adds the program and the proofs.

`meets` checks the program for every payload and every input at once; `on_pins` is the statement about the netlists of the Verilog.
`again` and `frames` are about any number of frames, one for each word that the host sends once the machine is on.  The session can end when the program looks for the next word, and then only the first 281 of the 313 clocks of the last picture are in it.  The next frame cuts nothing off.
The last line fails if a theorem depends on an axiom other than the three of Lean's logic and those that `bv_decide` adds in the proofs about the netlists.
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

/-- What it leaves open: the clocks that the first cell lasts longer, the words that the host sends, and the words that it finds at the end, most significant bit first. -/
def choice : Choice :=
  { lead := 1, tx := ["________________________hgfedcba".toList], rx := [] }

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

/-- The page is what the file says, and the file allows the choice. -/
theorem reads : Reads source [page] [choice] := ⟨_, rfl, by decide +kernel⟩

theorem loads : Boots (loadW 0 image) (loaded 0 image) := ⟨by decide +kernel, by decide +kernel⟩

/-- One evaluation for all payloads and all inputs. -/
theorem meets : (page.piece choice).d.check 8 (switched (loaded 0 image) 1) ((page.piece choice).tx.map fun f => (0, f)) [(0, (page.piece choice).rx)] = true := by
  decide +kernel

/-- From reset, over the SPI pins: load the program, send the words, switch the machine on.  From that clock on, for every payload, every length of the breaks and every waveform on the input pins that
is high until then and fits the picture, the output pins show the picture, and the host's words are in the RX FIFO at its end.  `Piece.OnPins` says it in full. -/
theorem on_pins : Says source [choice] fun l => ∀ x ∈ l, x.OnPins (loadW 0 image) := reads.one (Piece.on_pins loads (by decide +kernel) meets)

/-- Frame after frame: one more evaluation, of the first 281 clocks, from every state in which the program comes back to its `pull`.  Each list has
places of bits that have changed together since the program was loaded; place `32 * r + i` is bit `i` of X, Y, ISR, CRC, the levels or the
directions of the pins, for `r` from 0 to 5. -/
theorem again : (page.piece choice).d.again 8 (switched (loaded 0 image) 1) 0 [List.range' 0 64] 281 (.ofText "________________________hgfedcba") (page.piece choice).rx = true := by
  decide +kernel

/-- Any number of words, each with a payload in the form that `choice` has, sent over SPI at any times once the machine is on, as long as the host keeps up and no word is lost, and any inputs that are high until the machine is on and fit the picture in the first 281 clocks of each frame.  Each word gives the picture, from the clock on in which the program looks for a word and finds it.  It looks from 281 clocks after the
start of a frame on, and the next frame begins 326 clocks after it at the earliest.  All 313 clocks of the picture are over before it moves a pin, so it cuts nothing off.  All of this is about the clocks of
the session, which has to last until the program looks for a word again.  If it ends right then, 281 clocks of the last picture are in it, and if it goes on until the picture is over, all 313.  In between the pins are as in the first column, and what the
host reads are the words of the frames in order.  `Piece.Repeats` and `Drawing.Repeats` say it in full. -/
theorem frames : Says source [choice] fun l => ∀ x ∈ l, x.Repeats (loadW 0 image) 281 1 313 :=
  reads.one (Piece.repeats loads (by decide +kernel) rfl (by decide +kernel) again)

run_cmd Corollary.Axioms.check `Wave [``meets, ``on_pins, ``again, ``frames] [`Rtl]

end Drawn.lin_header
