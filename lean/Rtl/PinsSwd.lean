import Rtl.Boot
import Corollary.Proofs.Swd

/-!
# SWD pin behavior

These are theorems about the Verilog with the SWD program on it. After a reset the host loads the
program on machine 0 over the SPI port, queues the words of one transaction, switches the machine on
and leaves the port alone. On SWCLK (`uo_out[5]`) and SWDIO (`uio[3]`) sits the target model of
`Corollary.Programs.Swd`. It checks the framing and the parity of the request, always answers OK,
takes or sends one data word with its parity bit, and records what it got. What we look at is what
the target recorded, and the RX FIFO inside the chip at the end, not a host read. The acknowledge
shows up only there.

There is one register each way: a write to SELECT (address 8) and a read of DPIDR (address 0). The
data words are made of one byte `b`, as `b ++ 0xA5 ++ ~~~b ++ b`. `pins_swd_write` and
`pins_swd_read` are about the image as `corollary emit` writes it, at divider 1.
-/

namespace Rtl.Chip
open Corollary Corollary.Proofs Corollary.Programs

-- the kernel evaluates the runs, and the elaborator must not try to
attribute [local irreducible] runCollect runPads ChipState.step ChipState.hostWrite
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The writes of a host that does one SWD transaction, `words`, at divider `d`. -/
def swdW (d : Nat) (words : List Word) : List (BitVec 7 × Word) := bootW swdSm (swd d) words

/-- Moving the time line doesn't change the target. -/
theorem targetOf_later (k : Nat) (env : Env) : targetOf (later k env) = targetOf env := by cases env <;> rfl

/-- The target doesn't change while SWCLK stays low. -/
theorem swd_still (rd : List Word) (o : ChipOut) (h : (!Lanes.pinOf swdClk o) = true) : ((swdEnv rd).pads 0 o).2 = swdEnv rd := by
  have h : drivenLevel o swdClk = false := by simpa [Lanes.pinOf, drivenLevel, swdClk] using h
  simp only [swdEnv, Env.pads, h, SwdTarget.step]
  rfl

/-- At the end of the session `swdW` at the pins, the target and the RX FIFO are as after the run of
the model from `swdStart`. -/
theorem swd_run {d n : Nat} (hn : 3 + n = swdCycles d) (hb : Boots (loadW swdSm (swd d)) (loaded swdSm (swd d)))
    (hq : ((bootRuns (loadW swdSm (swd d)) ++ [(1, (loaded swdSm (swd d)).outputs)]).all fun x => !Lanes.pinOf swdClk x.2) = true)
    (words rd : List Word) (hm : blindTwice (swdStart d words) = true) :
    let run := onPins (swdW d words) n (swdEnv rd)
    targetOf run.2.2 = targetOf (runPads (swdStart d words) (swdEnv rd) (swdCycles d)).2.2 ∧
      rxOfR run.2.1.chip swdSm = ((runPads (swdStart d words) (swdEnv rd) (swdCycles d)).2.1.sm swdSm).rx.data := by
  have h := onPins_peer hb (sm := swdSm) (by decide) words (1 <<< swdSm) n (env := swdEnv rd) (S := swdStart d words)
    (fun o => !Lanes.pinOf swdClk o) hq (fun _ _ => rfl) (swd_still rd) (fun _ => rfl)
    (ready_eq 0 1 _ (atRest_iff.mp hb.rest).1) (settles_blind hm _ _ _)
  have e : (runPads (swdStart d words) (swdEnv rd) (swdCycles d)).2 = (runCollect (swdStart d words) (swdEnv rd) (swdCycles d)).2 := by
    rw [runPads_eq, Lanes.runCollect_eq]
  rw [hn] at h
  intro run
  have hr : run = onPins (sessionW (loadW swdSm (swd d)) swdSm words (1 <<< swdSm) []) n (swdEnv rd) := rfl
  rw [hr, e, ← targetOf_later (onClock (loadW swdSm (swd d)) words.length), h.2.2.2]
  exact ⟨rfl, h.2.1 swdSm⟩

/-- **A write at the pins, with the emitted image**, at divider 1. The target has one request, the
one that the host packed, with good framing and parity, and one data word, `swdDataOf b`, with good
parity. The RX FIFO holds the acknowledge OK. -/
theorem pins_swd_write (b : BitVec 8) :
    let run := onPins (swdW 1 (swdWrite false 2 (swdDataOf b))) 253 (swdEnv [])
    (targetOf run.2.2).map (fun t => (t.requests, t.written)) =
        some ([((swdRequestByte false false 2).toNat, true)], [((swdDataOf b).toNat, true)]) ∧
      rxOfR run.2.1.chip swdSm = [swdAckOk] := by
  have hm : ∀ b, blindTwice (swdStart 1 (swdWrite false 2 (swdDataOf b))) = true := by decide +kernel
  have h := swd_run (d := 1) (n := 253) (by decide) ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)
    (swdWrite false 2 (swdDataOf b)) [] (hm b)
  have k := swd_write_delivers_div1 b
  intro run
  rw [show targetOf run.2.2 = _ from h.1, show rxOfR run.2.1.chip swdSm = _ from h.2]
  simp only [swdWriteResult, swdWriteRun] at k
  split at k
  · rename_i t ht
    simp only [Prod.mk.injEq] at k
    rw [ht, k.2.2, Option.map_some, k.1, k.2.1]
    exact ⟨rfl, rfl⟩
  · simp at k

/-- **A read at the pins, with the emitted image**, at divider 1. The target has one request, the
one that the host packed, with good framing and parity, and has moved on to its next word. The RX
FIFO holds the acknowledge OK, the word that the target had, `swdDataOf b`, and its parity. -/
theorem pins_swd_read (b : BitVec 8) :
    let run := onPins (swdW 1 (swdRead false 0)) 253 (swdEnv [swdDataOf b])
    (targetOf run.2.2).map (fun t => (t.requests, t.readIdx)) = some ([((swdRequestByte false true 0).toNat, true)], 1) ∧
      rxOfR run.2.1.chip swdSm = [swdAckOk, swdDataOf b, swdParityWord (swdDataOf b)] := by
  have h := swd_run (d := 1) (n := 253) (by decide) ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)
    (swdRead false 0) [swdDataOf b] (by decide +kernel)
  have k := swd_read_returns_div1 b
  intro run
  rw [show targetOf run.2.2 = _ from h.1, show rxOfR run.2.1.chip swdSm = _ from h.2]
  simp only [swdReadResult, swdReadRun] at k
  split at k
  · rename_i t ht
    simp only [Prod.mk.injEq] at k
    rw [ht, k.2.2, Option.map_some, k.1, k.2.1]
    exact ⟨rfl, rfl⟩
  · simp at k

/-- `pins_swd_write` at divider 2, which is the setting of the scenario. -/
theorem pins_swd_write_div2 (b : BitVec 8) :
    let run := onPins (swdW 2 (swdWrite false 2 (swdDataOf b))) 493 (swdEnv [])
    (targetOf run.2.2).map (fun t => (t.requests, t.written)) =
        some ([((swdRequestByte false false 2).toNat, true)], [((swdDataOf b).toNat, true)]) ∧
      rxOfR run.2.1.chip swdSm = [swdAckOk] := by
  have hm : ∀ b, blindTwice (swdStart 2 (swdWrite false 2 (swdDataOf b))) = true := by decide +kernel
  have h := swd_run (d := 2) (n := 493) (by decide) ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)
    (swdWrite false 2 (swdDataOf b)) [] (hm b)
  have k := swd_write_delivers b
  intro run
  rw [show targetOf run.2.2 = _ from h.1, show rxOfR run.2.1.chip swdSm = _ from h.2]
  simp only [swdWriteResult, swdWriteRun] at k
  split at k
  · rename_i t ht
    simp only [Prod.mk.injEq] at k
    rw [ht, k.2.2, Option.map_some, k.1, k.2.1]
    exact ⟨rfl, rfl⟩
  · simp at k

end Rtl.Chip
