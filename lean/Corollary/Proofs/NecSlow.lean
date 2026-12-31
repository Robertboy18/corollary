import Corollary.Proofs.Nec

/-!
# NEC with a slow sender

`nec_rx_decodes_slow`: at 46 clocks per burst, which is 9.5 % too slow, every command is still
received. The receiver, the frames and what the theorem covers are as in `Corollary.Proofs.Nec`. The
check takes minutes, so it has a file of its own.
-/

namespace Corollary.Proofs

set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- one evaluation at a time, so that their memory does not add up
set_option Elab.async false

/-- **A sender that is 9.5 % too slow is still received**, for every command. -/
theorem nec_rx_decodes_slow : ∀ c : BitVec 8, necRun 4 46 (necTestWord c) = [necTestWord c] :=
  necCheck_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Corollary.Proofs
