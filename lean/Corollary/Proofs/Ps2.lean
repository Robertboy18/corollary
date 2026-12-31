import Corollary.Lanes.Check
import Corollary.Scenarios.Ps2

/-!
# Receiving a PS/2 key press

PS/2 is how keyboards and mice were connected before USB. The keyboard gives both the clock and the
data, and sends each byte as eleven bits: a start bit, eight data bits, an odd parity bit and a stop
bit.

* `ps2_rx_frame`: for every byte, the receiver at divider 2 turns such a frame into one word, with
  the data at bits 22 to 29, the parity bit at bit 30 and the stop bit at bit 31.
  `ps2_rx_frame_div1` says the same at divider 1.

The clock in these frames is low for 40 clocks and high for 40 (`ps2Half`). That's far faster than a
keyboard, where each takes 30 to 50 us.
-/

namespace Corollary.Proofs

open Programs

-- the kernel evaluates the runs, and the elaborator must not try to
attribute [local irreducible] runCollect ChipState.step ChipState.hostWrite
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- How long the keyboard's clock is low, and how long it's high, in clocks. -/
def ps2Half : Nat := 40

/-- The chip with the PS/2 receiver at divider `d` loaded and switched on. -/
def ps2Start (d : Nat) : ChipState := enable (loaded ps2Sm (ps2Rx d)) (1 <<< ps2Sm)

/-- What is in the RX FIFO after one frame with the byte `b`. -/
def ps2Result (d : Nat) (b : BitVec 8) : List Word :=
  ((runCollect (ps2Start d) (.stimulus (ps2Frame 4 ps2Half b)) (4 + 24 * ps2Half)).2.1.sm ps2Sm).rx.data

/-- The odd parity bit: 1 when the byte has an even number of ones, so that the nine bits together
have an odd number. -/
def oddParity (b : BitVec 8) : Bool :=
  (List.range 8).foldl (fun n i => n + (if b.getLsbD i then 1 else 0)) 0 % 2 = 0

/-- The word that should arrive: stop bit, parity bit and the byte. -/
def ps2Expected (b : BitVec 8) : Word :=
  ((1 : Word) <<< 31) ||| ((if oddParity b then 1 else 0 : Word) <<< 30) ||| (b.setWidth 32 <<< 22)

/-- If one evaluation over all bytes finds the right words, then every byte is received. -/
theorem ps2Result_of_check {d : Nat} (hs : (ps2Start d).sms.size = numSM)
    (h : Lanes.check (2 ^ 8) (ps2Start d) (fun a => ps2Frame 4 ps2Half (BitVec.ofNat 8 a)) (fun _ => 4 + 24 * ps2Half)
      (Lanes.segments (2 ^ 8) (fun _ => 4 + 24 * ps2Half) fun a => ps2Frame 4 ps2Half (BitVec.ofNat 8 a))
      [Lanes.start 8 (ps2Start d) [] .stim .idle] (List.range (2 ^ 8))
      (fun a _ x => (x.st.sm ps2Sm).rx.data == [ps2Expected (BitVec.ofNat 8 a)]) = true) (b : BitVec 8) :
    ps2Result d b = [ps2Expected b] := by
  obtain ⟨_, -, h⟩ := Lanes.collect_all (w := 8) (N := fun _ => 4 + 24 * ps2Half) (F := ps2Start d) (ws := []) (p := .stim)
    (sched := fun b => ps2Frame 4 ps2Half b) (P := fun b _ st _ => (st.sm ps2Sm).rx.data == [ps2Expected b]) hs h
    (st := fun _ => ps2Start d) (env := fun b => .stimulus (ps2Frame 4 ps2Half b))
    (fun _ => List.foldl_nil) (fun b => by simp [Lanes.Peer.at]) b
  exact eq_of_beq h

/-- **Every byte is received, with the right parity bit and stop bit**, at divider 2. -/
theorem ps2_rx_frame : ∀ b : BitVec 8, ps2Result 2 b = [ps2Expected b] :=
  ps2Result_of_check (by decide +kernel) (by decide +kernel)

/-- **Every byte is received, with the right parity bit and stop bit**, at divider 1, the setting of
the firmware that `corollary emit` writes. -/
theorem ps2_rx_frame_div1 : ∀ b : BitVec 8, ps2Result 1 b = [ps2Expected b] :=
  ps2Result_of_check (by decide +kernel) (by decide +kernel)

end Corollary.Proofs
