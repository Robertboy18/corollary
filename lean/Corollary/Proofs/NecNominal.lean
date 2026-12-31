import Corollary.Proofs.Nec

/-!
# NEC at the nominal rate

`nec_rx_decodes`: at 42 clocks per burst, the normal rate, every command is received. The receiver,
the frames and what the theorem covers are as in `Corollary.Proofs.Nec`. The check takes minutes, so
it has a file of its own.
-/

namespace Corollary.Proofs

open Programs

set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- one evaluation at a time, so that their memory does not add up
set_option Elab.async false

/-- **Every command is received at the normal rate.** -/
theorem nec_rx_decodes : ∀ c : BitVec 8, necRun 4 (necPeriod 4) (necTestWord c) = [necTestWord c] :=
  necCheck_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Corollary.Proofs
