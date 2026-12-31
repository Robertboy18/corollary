import Rtl.Boot
import Corollary.Proofs.Ps2

/-!
# PS/2 receive pins

These are theorems about the Verilog with the PS/2 program on it. After a reset the host loads the
program over the SPI port, switches its machine on and leaves the port alone. A device sends one
frame on `ui_in[3]` (data) and `ui_in[4]` (clock), and both are high before it. What we look at is
the RX FIFO inside the chip at the end, not a host read.

The clock of the frame has half periods of 40 core clocks. That's far faster than a keyboard, which
has 30 to 50 us.
-/

namespace Rtl.Chip
open Corollary Corollary.Proofs Corollary.Programs

-- the kernel evaluates the runs, and the elaborator must not try to
attribute [local irreducible] runCollect ChipState.step ChipState.hostWrite
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The writes of a host that loads the PS/2 receiver at divider `d` and starts it. -/
def ps2W (d : Nat) : List (BitVec 7 × Word) := bootW ps2Sm (ps2Rx d) []

/-- If the model receives every byte (`h`), so does the Verilog in the session `ps2W` at its pins.
The other hypotheses are about the load and the frame, and evaluation settles them. -/
theorem ps2_run {d : Nat} (hb : Boots (loadW ps2Sm (ps2Rx d)) (loaded ps2Sm (ps2Rx d)))
    (hm : meets (withSync (UartTx.idlePads (loaded ps2Sm (ps2Rx d)).outputs) (UartTx.idlePads (loaded ps2Sm (ps2Rx d)).outputs) (ps2Start d))
      (ps2Start d) = true)
    (hs : ∀ b : BitVec 8, highUntil (onClock (loadW ps2Sm (ps2Rx d)) 0) (ps2Frame (onClock (loadW ps2Sm (ps2Rx d)) 0 + 4) ps2Half b) = true ∧
      (ps2Frame (onClock (loadW ps2Sm (ps2Rx d)) 0 + 4) ps2Half b).map (fun x => (x.1 - onClock (loadW ps2Sm (ps2Rx d)) 0, x.2)) =
        ps2Frame 4 ps2Half b ∧ highUntil 2 (ps2Frame 4 ps2Half b) = true)
    (h : ∀ b, ps2Result d b = [ps2Expected b]) (b : BitVec 8) :
    rxOfR (onPins (ps2W d) 961 (.stimulus (ps2Frame (onClock (loadW ps2Sm (ps2Rx d)) 0 + 4) ps2Half b))).2.1.chip ps2Sm = [ps2Expected b] :=
  ((onPins_stim hb (sm := ps2Sm) (by decide) [] (1 <<< ps2Sm) 961 (S := ps2Start d) (hs b).1 (hs b).2.1 rfl
    (settles_stim hm (hs b).2.2)).2.1 ps2Sm).trans (h b)

/-- **A frame at the pins, with the emitted image**, at divider 1. For every byte `b`, a frame that
begins four clocks after the machine is switched on leaves one word in the RX FIFO: the byte in bits
29..22, its odd parity bit in bit 30 and the stop bit in bit 31. -/
theorem pins_ps2 (b : BitVec 8) :
    rxOfR (onPins (ps2W 1) 961 (.stimulus (ps2Frame (onClock (loadW ps2Sm (ps2Rx 1)) 0 + 4) ps2Half b))).2.1.chip ps2Sm = [ps2Expected b] :=
  ps2_run ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ps2_rx_frame_div1 b

/-- **A frame at the pins at divider 2.** For every byte `b` it leaves the same word in the RX FIFO
as in `pins_ps2`. -/
theorem pins_ps2_div2 (b : BitVec 8) :
    rxOfR (onPins (ps2W 2) 961 (.stimulus (ps2Frame (onClock (loadW ps2Sm (ps2Rx 2)) 0 + 4) ps2Half b))).2.1.chip ps2Sm = [ps2Expected b] :=
  ps2_run ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) ps2_rx_frame b

end Rtl.Chip
