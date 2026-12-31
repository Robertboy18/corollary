import Corollary.Proofs.Nec

/-!
# NEC with the shipped divider

`nec_rx_decodes_shipped`: with the divider of the firmware that `corollary emit` writes, every
command is received from a frame in real time. A burst is 562.5 us, which is 14,062.5 clocks at 25
MHz, and the frames here have 14,062. The receiver, the frames and what the theorem covers are as in
`Corollary.Proofs.Nec`. The check takes minutes, so it has a file of its own.
-/

namespace Corollary.Proofs

open Programs

set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- one evaluation at a time, so that their memory does not add up
set_option Elab.async false

/-- **Every command is received with the divider that we ship**, at 14,062 clocks per burst. -/
theorem nec_rx_decodes_shipped : ∀ c : BitVec 8, necRun necDiv 14062 (necTestWord c) = [necTestWord c] :=
  necCheck_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Corollary.Proofs
