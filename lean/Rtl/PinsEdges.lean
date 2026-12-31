import Rtl.Boot
import Corollary.Proofs.Edges

/-!
# Edge timer pins

A theorem about the Verilog with the image `edges` as `corollary emit` writes it. After a reset the
host loads the program over the SPI port, switches its machine on and leaves the port alone. The pin
that the timer watches, `ui_in[7]`, is high, goes low ten clocks after the machine is switched on,
and then changes three more times. What we look at is the RX FIFO inside the chip at the end.
-/

namespace Rtl.Chip
open Corollary Corollary.Proofs Corollary.Programs

-- the kernel evaluates the runs, and the elaborator must not try to
attribute [local irreducible] runCollect ChipState.step ChipState.hostWrite
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The writes of a host that loads the edge timer and starts it. -/
def edgesW : List (BitVec 7 × Word) := bootW edgesSm (edges 1) []

/-- The pads for a waveform that is low for `a` clocks, high for `b` and low for 20, on the time
line of the session. -/
def edgesPads (a b : Nat) : List (Nat × BitVec 20) :=
  (0, BitVec.allOnes 20) :: pinRuns edgesPin (onClock (loadW edgesSm (edges 1)) 0 + edgesT0) [(false, a), (true, b), (false, 20)]

/-- **Four edges at the pins, with the emitted image.** The low phase takes `4 + a` clocks and the
high phase `4 + b`, for every `a` and `b` below 64, and then comes a low phase of 20. The RX FIFO
holds four words. They name the levels high, low, high, low in this order, and the times of the
edges, rebuilt from the lengths that the words report, are 5 or 6 clocks after the edges on the pin. -/
theorem pins_edges (a b : BitVec 6) :
    let words := rxOfR (onPins edgesW (47 + a.toNat + b.toNat) (.stimulus (edgesPads (4 + a.toNat) (4 + b.toNat)))).2.1.chip edgesSm
    (edgesViewOf (4 + a.toNat) (4 + b.toNat) words).1 = [true, false, true, false] ∧
      ∀ lag ∈ (edgesViewOf (4 + a.toNat) (4 + b.toNat) words).2, lag = 5 ∨ lag = 6 := by
  have hb : Boots (loadW edgesSm (edges 1)) (loaded edgesSm (edges 1)) := ⟨by decide +kernel, by decide +kernel⟩
  have hm : meets (withSync (UartTx.idlePads (loaded edgesSm (edges 1)).outputs) (UartTx.idlePads (loaded edgesSm (edges 1)).outputs)
      edgesChip) edgesChip = true := by decide +kernel
  have hs : ∀ a b : BitVec 6, highUntil (onClock (loadW edgesSm (edges 1)) 0) (edgesPads (4 + a.toNat) (4 + b.toNat)) = true ∧
      (edgesPads (4 + a.toNat) (4 + b.toNat)).map (fun x => (x.1 - onClock (loadW edgesSm (edges 1)) 0, x.2)) =
        edgesSched (4 + a.toNat) (4 + b.toNat) ∧ highUntil 2 (edgesSched (4 + a.toNat) (4 + b.toNat)) = true := by decide +kernel
  have h := (onPins_stim hb (sm := edgesSm) (by decide) [] (1 <<< edgesSm) (47 + a.toNat + b.toNat) (S := edgesChip) (hs a b).1 (hs a b).2.1 rfl
    (settles_stim hm (hs a b).2.2)).2.1 edgesSm
  intro words
  rw [show words = _ from h, show 3 + (47 + a.toNat + b.toNat) = edgesT0 + (4 + a.toNat) + (4 + b.toNat) + 32 by unfold edgesT0; omega,
    ← edgesView_eq]
  exact edges_reports a b

end Rtl.Chip
