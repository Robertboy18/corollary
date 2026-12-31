import Rtl.Boot
import Corollary.Proofs.NecShipped
import Corollary.Proofs.NecNominal

/-!
# NEC receive pins

These are theorems about the Verilog with the NEC program on it. After a reset the host loads the
program over the SPI port, switches its machine on and leaves the port alone. An infrared receiver
module sends one frame on `ui_in[3]`, which is high before it. What we look at is the RX FIFO inside
the chip at the end, not a host read.

The frames carry the command `c` and the address `c.rotateLeft 3`. So every value of each byte
occurs, but only 256 of the 65,536 pairs.
-/

namespace Rtl.Chip
open Corollary Corollary.Proofs Corollary.Programs

-- the kernel evaluates the runs, and the elaborator must not try to
attribute [local irreducible] runCollect ChipState.step ChipState.hostWrite
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The writes of a host that loads the NEC receiver at divider `d` and starts it. -/
def necW (d : Nat) : List (BitVec 7 × Word) := bootW necSm (necRx d) []

/-- The pin during a frame for the command `c` that begins seven clocks after the machine is on, at
`period` clocks per burst period. -/
def necEnv (d period : Nat) (c : BitVec 8) : Env :=
  .stimulus ((0, BitVec.allOnes 20) :: necFrame (onClock (loadW necSm (necRx d)) 0 + 7) period (necTestWord c))

/-- If the model decodes every command (`h`), so does the Verilog in the session `necW` at its pins.
The other hypotheses are about the load and the frame, and evaluation settles them. -/
theorem nec_run {d period : Nat} (hb : Boots (loadW necSm (necRx d)) (loaded necSm (necRx d)))
    (hm : meets (withSync (UartTx.idlePads (loaded necSm (necRx d)).outputs) (UartTx.idlePads (loaded necSm (necRx d)).outputs)
      (enable (loaded necSm (necRx d)) (1 <<< necSm))) (enable (loaded necSm (necRx d)) (1 <<< necSm)) = true)
    (hs : ∀ c : BitVec 8, highUntil (onClock (loadW necSm (necRx d)) 0)
        ((0, BitVec.allOnes 20) :: necFrame (onClock (loadW necSm (necRx d)) 0 + 7) period (necTestWord c)) = true ∧
      ((0, BitVec.allOnes 20) :: necFrame (onClock (loadW necSm (necRx d)) 0 + 7) period (necTestWord c)).map
        (fun x => (x.1 - onClock (loadW necSm (necRx d)) 0, x.2)) = (0, BitVec.allOnes 20) :: necFrame 7 period (necTestWord c) ∧
      highUntil 2 ((0, BitVec.allOnes 20) :: necFrame 7 period (necTestWord c)) = true)
    (h : ∀ c, necRun d period (necTestWord c) = [necTestWord c]) (c : BitVec 8) :
    rxOfR (onPins (necW d) (4 + (necFrameLen (necTestWord c) + 4) * period) (necEnv d period c)).2.1.chip necSm = [necTestWord c] := by
  have e := (onPins_stim hb (sm := necSm) (by decide) [] (1 <<< necSm) (4 + (necFrameLen (necTestWord c) + 4) * period)
    (S := enable (loaded necSm (necRx d)) (1 <<< necSm)) (hs c).1 (hs c).2.1 rfl (settles_stim hm (hs c).2.2)).2.1 necSm
  rw [show 3 + (4 + (necFrameLen (necTestWord c) + 4) * period) = 7 + (necFrameLen (necTestWord c) + 4) * period by omega] at e
  exact e.trans (h c)

/-- **A frame at the pins, with the emitted image**, at divider 1,339 and in real time for a 25 MHz
clock: a burst period is 14,062 clocks (562.5 us are 14,062.5). For every command `c` the RX FIFO
holds one word, the four bytes of the frame. -/
theorem pins_nec (c : BitVec 8) :
    rxOfR (onPins (necW necDiv) (4 + (necFrameLen (necTestWord c) + 4) * 14062) (necEnv necDiv 14062 c)).2.1.chip necSm = [necTestWord c] :=
  nec_run ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) nec_rx_decodes_shipped c

/-- **A frame at the pins at divider 4**, with 42 clocks per burst period. For every command `c` the
RX FIFO holds one word, the four bytes of the frame. -/
theorem pins_nec_div4 (c : BitVec 8) :
    rxOfR (onPins (necW 4) (4 + (necFrameLen (necTestWord c) + 4) * necPeriod 4) (necEnv 4 (necPeriod 4) c)).2.1.chip necSm = [necTestWord c] :=
  nec_run ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) nec_rx_decodes c

end Rtl.Chip
