import Corollary.Lanes.Check
import Corollary.Scenarios.Nec

/-!
# NEC sender timing tolerance

NEC is the code that many remote controls send: a long burst of light and then 32 bits, each a short
burst and a short or a long pause. The receiver has no clock from the sender, so the question is how
much too fast or too slow the sender can be. These theorems give the receiver one frame on its pin,
on machine 0, at divider 4 where nothing else is said. The normal rate is 10.5 execution cycles for
a burst, which is 42 clocks here.

* `nec_rx_decodes` (`Corollary.Proofs.NecNominal`): at 42 clocks per burst, every command byte is
  decoded to the word with the frame's four bytes.
* `nec_rx_decodes_fast` (`Corollary.Proofs.NecFast`), `nec_rx_decodes_slow`
  (`Corollary.Proofs.NecSlow`): the same when the sender is 4.8 % too fast (40) or 9.5 % too slow
  (46).
* `nec_rx_decodes_shipped` (`Corollary.Proofs.NecShipped`): the same with the divider that the
  emitted firmware has and frames in real time for a 25 MHz clock.
* `nec_rx_no_margin`: at 39 clocks per burst, just under the ten execution cycles that the program
  was written for, a frame is not received correctly. That's why the divider isn't the nominal one.

The address in the frame is the command rotated left by three bits. So every byte occurs as an
address and as a command, but only 256 of the 65,536 pairs are run. Each theorem is about one frame
from reset. Lean's kernel runs the packed chip model of `Corollary.Lanes`, 32 commands at a time
(`necCheck`), and each rate takes minutes, so it has a file of its own. With the real divider the
two clocks of the input synchronizer are a much smaller part of a burst than they are here.
-/

namespace Corollary.Proofs

open Programs

-- the kernel evaluates the runs, and the elaborator must not try to
attribute [local irreducible] runCollect ChipState.step ChipState.hostWrite
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- one evaluation at a time, so that their memory does not add up
set_option Elab.async false

/-- The RX FIFO after one frame with the word `w`, at `period` clocks per burst. -/
def necRun (d period : Nat) (w : Word) : List Word :=
  let st := enable (loaded necSm (necRx d)) (1 <<< necSm)
  let env : Env := .stimulus ((0, BitVec.allOnes 20) :: necFrame 7 period w)
  ((runCollect st env (7 + (necFrameLen w + 4) * period)).2.1.sm necSm).rx.data

/-- The frame for the command `c`, with `c` rotated by three bits as the address. -/
def necTestWord (c : BitVec 8) : Word := necWord (c.rotateLeft 3) c

/-- The levels at the receiver's pin during the frame for `c`, at `period` clocks per burst. -/
def necSched (period : Nat) (c : BitVec 8) : List (Nat × BitVec 20) :=
  (0, BitVec.allOnes 20) :: necFrame 7 period (necTestWord c)

/-- How many cycles a run with the frame for `c` takes. -/
def necCycles (period : Nat) (c : BitVec 8) : Nat := 7 + (necFrameLen (necTestWord c) + 4) * period

/-- If one evaluation over all commands says `P` about the words received, then `P` holds for each
command. -/
theorem necRun_of_check {w : Nat} (c : BitVec w → BitVec 8) (P : BitVec 8 → List Word → Bool) {d period : Nat}
    (hs : (enable (loaded necSm (necRx d)) (1 <<< necSm)).sms.size = numSM)
    (h : Lanes.check (2 ^ w) (enable (loaded necSm (necRx d)) (1 <<< necSm))
      (fun a => necSched period (c (BitVec.ofNat w a))) (fun a => necCycles period (c (BitVec.ofNat w a)))
      (Lanes.segments (2 ^ w) (fun a => necCycles period (c (BitVec.ofNat w a)))
        fun a => necSched period (c (BitVec.ofNat w a)))
      [Lanes.start w (enable (loaded necSm (necRx d)) (1 <<< necSm)) [] .stim .idle] (List.range (2 ^ w))
      (fun a _ x => P (c (BitVec.ofNat w a)) (x.st.sm necSm).rx.data) = true) (b : BitVec w) :
    P (c b) (necRun d period (necTestWord (c b))) = true := by
  obtain ⟨_, -, h⟩ := Lanes.collect_all (N := fun b => necCycles period (c b)) (sched := fun b => necSched period (c b))
    (P := fun b _ st _ => P (c b) (st.sm necSm).rx.data) hs h
    (st := fun _ => enable (loaded necSm (necRx d)) (1 <<< necSm)) (env := fun b => .stimulus (necSched period (c b)))
    (fun _ => List.foldl_nil) (fun b => by simp [Lanes.Peer.at]) b
  simp only [necSched, necCycles] at h
  unfold necRun
  exact h

/-- Whether the program at divider `d` receives the 32 commands with the high bits `hi`, at `period`
clocks per burst. One evaluation. -/
def necCheck (d period : Nat) (hi : BitVec 3) : Bool :=
  Lanes.check (2 ^ 5) (enable (loaded necSm (necRx d)) (1 <<< necSm))
    (fun a => necSched period (hi ++ BitVec.ofNat 5 a)) (fun a => necCycles period (hi ++ BitVec.ofNat 5 a))
    (Lanes.segments (2 ^ 5) (fun a => necCycles period (hi ++ BitVec.ofNat 5 a)) fun a => necSched period (hi ++ BitVec.ofNat 5 a))
    [Lanes.start 5 (enable (loaded necSm (necRx d)) (1 <<< necSm)) [] .stim .idle] (List.range (2 ^ 5))
    fun a _ x => (x.st.sm necSm).rx.data == [necTestWord (hi ++ BitVec.ofNat 5 a)]

/-- When all eight evaluations pass, every command is received. -/
theorem necCheck_sound {d period : Nat} (hs : (enable (loaded necSm (necRx d)) (1 <<< necSm)).sms.size = numSM)
    (h0 : necCheck d period 0 = true) (h1 : necCheck d period 1 = true)
    (h2 : necCheck d period 2 = true) (h3 : necCheck d period 3 = true) (h4 : necCheck d period 4 = true)
    (h5 : necCheck d period 5 = true) (h6 : necCheck d period 6 = true) (h7 : necCheck d period 7 = true) (c : BitVec 8) :
    necRun d period (necTestWord c) = [necTestWord c] := by
  have hc : ∀ c : BitVec 8, c.extractLsb' 5 3 ++ c.extractLsb' 0 5 = c := by decide +kernel
  have h8 : ∀ hi : BitVec 3, hi = 0 ∨ hi = 1 ∨ hi = 2 ∨ hi = 3 ∨ hi = 4 ∨ hi = 5 ∨ hi = 6 ∨ hi = 7 := by decide
  have h : ∀ hi, necCheck d period hi = true := fun hi => by
    rcases h8 hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
  have := necRun_of_check (w := 5) (fun b => c.extractLsb' 5 3 ++ b) (fun c l => l == [necTestWord c]) hs (h (c.extractLsb' 5 3))
    (c.extractLsb' 0 5)
  rw [hc] at this
  exact eq_of_beq this

-- only the kernel evaluates it
attribute [irreducible] necCheck

/-- Just under ten execution cycles per burst, a frame is not received correctly. -/
theorem nec_rx_no_margin : necRun 4 39 (necTestWord 0xC3) ≠ [necTestWord 0xC3] :=
  ne_of_beq_false ((Bool.not_eq_true' _).mp
    (necRun_of_check (w := 0) (fun _ => 0xC3) (fun c l => !(l == [necTestWord c])) (by decide +kernel) (by decide +kernel) 0))

end Corollary.Proofs
