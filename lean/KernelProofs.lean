import Corollary.Proofs.UartStream
import Corollary.Axioms

/-!
# Two theorems to start with

If you want to see one result of this repository without reading all of it, take these two: with
divider 1 and with divider 3, the transmitter sends every byte as a correct UART frame. They are
instances of `uart_tx_frame` in `Corollary.Proofs.UartStream`, which holds for more. The proof there
rests on a few facts about how the program sends one byte, which Lean's kernel checks for all 256
bytes by computing, and an induction that puts the bytes one after the other.

`lake build KernelProofs` builds them, in seconds once `Corollary` is there. The last line fails if
one of them rests on an axiom other than `propext`, `Classical.choice` and `Quot.sound`, the three
of Lean's logic.
-/

namespace Corollary.Proofs

/-- Every byte goes out as a correct 8N1 frame with the divider set to 1. -/
theorem uart_tx_frame_div1_kernel : ∀ b : BitVec 8, uartTxTrace 1 b 16 = uartTxExpected 1 b 16 :=
  fun b => uart_tx_frame (.inl rfl) b 16

/-- Every byte goes out as a correct 8N1 frame with the divider set to 3. -/
theorem uart_tx_frame_div3_kernel : ∀ b : BitVec 8, uartTxTrace 3 b 16 = uartTxExpected 3 b 16 :=
  fun b => uart_tx_frame (.inr rfl) b 16

end Corollary.Proofs

run_cmd Corollary.Axioms.check `KernelProofs
