import Rtl.ChipL
set_option linter.all false

/-!
# Connecting a host and a device

Two things are connected to the chip when it's in use: a host on its SPI pins, and some device on
the others, which reacts to what the chip does. Here the host follows a fixed waveform, the device
is one of the environments of `Corollary.Scenario`, and the complete chip runs in a loop with both.
`onPins_eq` says that the chip and the device behave as in the model. The theorems in
`Rtl/Pins*.lean` are about `onPins`.
-/

namespace Rtl.Chip
open Corollary Corollary.Proofs Corollary.Programs

/-- The levels of SCK, MOSI and CS_n in one clock. -/
abbrev HostPins := BitVec 1 × BitVec 1 × BitVec 1

/-- The chip's input pins, from the three levels of the host and the pad levels of the device. -/
def pinsWith (h : HostPins) (pads : BitVec 20) : Pins :=
  { ui_in := pads.extractLsb' 15 5 ++ h.2.2 ++ h.2.1 ++ h.1, uio_in := pads.extractLsb' 0 8 }

/-- The host's levels are on its three pins. -/
theorem pinsWith_host (h : HostPins) (pads : BitVec 20) : hostPins (pinsWith h pads) = h := by
  obtain ⟨x, y, z⟩ := h
  have k : ∀ (a : BitVec 5) (x y z : BitVec 1), (a ++ z ++ y ++ x : BitVec 8).extractLsb' 0 1 = x ∧
      (a ++ z ++ y ++ x : BitVec 8).extractLsb' 1 1 = y ∧ (a ++ z ++ y ++ x : BitVec 8).extractLsb' 2 1 = z := by decide
  obtain ⟨h1, h2, h3⟩ := k (pads.extractLsb' 15 5) x y z
  show (_, _, _) = (x, y, z)
  exact congr (congrArg Prod.mk h1) (congr (congrArg Prod.mk h2) h3)

/-- The device's levels are on the other five input pins. -/
theorem pinsWith_pads (h : HostPins) (pads : BitVec 20) : pads.extractLsb' 15 5 = (pinsWith h pads).ui_in.extractLsb' 3 5 := by
  have k : ∀ (a : BitVec 5) (x y z : BitVec 1), a = (a ++ z ++ y ++ x : BitVec 8).extractLsb' 3 5 := by decide
  exact k _ h.1 h.2.1 h.2.2

/-- `full_clock` for any pad levels that agree with the input pins. The bits of the output pins are
free, so the model can take the levels that the chip drives there. -/
theorem full_clock' (p : Pins) (f : Full) (st : ChipState) (h : Holds f.chip st) (ho : OneOp f.spi) (pads : BitVec 20)
    (h1 : pads.extractLsb' 0 8 = p.uio_in) (h2 : pads.extractLsb' 15 5 = p.ui_in.extractLsb' 3 5) :
    Holds (fullStep p f).chip (st.step pads (opOf f.spi)).1 ∧ OneOp (fullStep p f).spi := by
  refine ⟨?_, one_strobe _ _⟩
  apply chip_clock f.chip (wires (extS p f.spi) f.chip) (wired_wires _ _) st h (opOf f.spi)
  · have b1 : ∀ v : BitVec 1, v = 0#1 ∨ v = 1#1 := by decide
    unfold opOf
    rcases b1 f.spi.wr_strobe with hw | hw
    · rcases b1 f.spi.rd_strobe with hr | hr
      · rw [if_neg (by rw [hw]; decide), if_neg (by rw [hr]; decide)]; exact ⟨hw, hr⟩
      · rw [if_neg (by rw [hw]; decide), if_pos hr]; exact ⟨hw, hr, rfl⟩
    · have hr : f.spi.rd_strobe = 0#1 := by rcases ho with h | h; exact h; rw [hw] at h; exact absurd h (by decide)
      rw [if_pos hw]; exact ⟨hw, hr, rfl, rfl⟩
  · exact ⟨h1, h2⟩

/-- The loop: the output pins on every clock, and the registers and the device at the end. -/
def loopF : List HostPins → Nat → Full → Env → List ChipOut × Full × Env
  | [], _, f, env => ([], f, env)
  | h :: hs, k, f, env =>
      let p := env.pads k (outR f.chip)
      let r := loopF hs (k + 1) (fullStep (pinsWith h p.1) f) p.2
      (outR f.chip :: r.1, r.2)

/-- What the SPI port gets in the loop of `loopF`. -/
def loopIns : List HostPins → Nat → Full → Env → List Spi.In
  | [], _, _, _ => []
  | h :: hs, k, f, env =>
      let p := env.pads k (outR f.chip)
      spiIn (pinsWith h p.1) f :: loopIns hs (k + 1) (fullStep (pinsWith h p.1) f) p.2

/-- On its three pins, the SPI port gets the host's waveform. -/
theorem loopIns_pins : ∀ (hs : List HostPins) (k : Nat) (f : Full) (env : Env), (loopIns hs k f env).map pinsOf = hs
  | [], _, _, _ => rfl
  | h :: hs, k, f, env => by
      show pinsOf (spiIn (pinsWith h _) f) :: (loopIns hs (k + 1) _ _).map pinsOf = h :: hs
      rw [loopIns_pins hs]
      exact congrArg (· :: hs) (pinsWith_host h _)

/-- The model in a loop with the environment `env`, with a host operation or none in each clock. -/
def runL : List (Option HostOp) → Nat → ChipState → Env → List ChipOut × ChipState × Env
  | [], _, st, env => ([], st, env)
  | op :: ops, k, st, env =>
      let p := env.pads k st.outputs
      let r := runL ops (k + 1) (st.step p.1 op).1 p.2
      (st.outputs :: r.1, r.2)

/-- In a loop with the same environment the chip and the model agree, if the model is given the
operations that the SPI port decodes. -/
theorem loop_eq : ∀ (hs : List HostPins) (k : Nat) (f : Full) (st : ChipState) (env : Env), Holds f.chip st → OneOp f.spi →
    (loopF hs k f env).1 = (runL (spiRun (loopIns hs k f env) f.spi).1 k st env).1 ∧
    Holds (loopF hs k f env).2.1.chip (runL (spiRun (loopIns hs k f env) f.spi).1 k st env).2.1 ∧
    (loopF hs k f env).2.2 = (runL (spiRun (loopIns hs k f env) f.spi).1 k st env).2.2
  | [], _, _, _, _, h, _ => ⟨rfl, h, rfl⟩
  | h0 :: hs, k, f, st, env, h, ho => by
      have he := outputs_eq f.chip st h
      obtain ⟨h1, h2⟩ := full_clock' (pinsWith h0 (env.pads k st.outputs).1) f st h ho (env.pads k st.outputs).1 rfl (pinsWith_pads h0 _)
      have ih := loop_eq hs (k + 1) _ _ (env.pads k st.outputs).2 h1 h2
      unfold loopF loopIns; dsimp only
      rw [he]
      show st.outputs :: _ = st.outputs :: _ ∧ _
      exact ⟨congrArg (st.outputs :: ·) ih.1, ih.2⟩

/-- **A host session on the SPI pins, with a device on the other pins.** From reset, the waveform of
the register writes `ws` and then `n` clocks of rest, in a loop with `env`. -/
def onPins (ws : List (BitVec 7 × Word)) (n : Nat) (env : Env) : List ChipOut × Full × Env :=
  loopF (session ws ++ List.replicate n (0, 0, 1)) 0 resetF env

/-- The model beside `env`, with the register writes `ws`, each in the last bit of its SPI frame,
and then `n` clocks of rest. -/
def onModel (ws : List (BitVec 7 × Word)) (n : Nat) (env : Env) : List ChipOut × ChipState × Env :=
  runL (sessionOps ws ++ List.replicate n none) 0 {} env

/-- **In a session on the SPI pins the chip does what the model does.** The output pins are the same
on every clock, and at the end so are the words in the RX FIFOs, the interrupt flags and the device. -/
theorem onPins_eq (ws : List (BitVec 7 × Word)) (n : Nat) (env : Env) :
    (onPins ws n env).1 = (onModel ws n env).1 ∧
    (∀ k, rxOfR (onPins ws n env).2.1.chip k = ((onModel ws n env).2.1.sm k).rx.data) ∧
    (onPins ws n env).2.1.chip.top.ch_irq_0 = (onModel ws n env).2.1.shared.irq ∧
    (onPins ws n env).2.2 = (onModel ws n env).2.2 := by
  have key : (spiRun (loopIns (session ws ++ List.replicate n (0, 0, 1)) 0 resetF env) resetF.spi).1 =
      sessionOps ws ++ List.replicate n none := by
    obtain ⟨a, b, e, ha, hb⟩ := List.map_eq_append_iff.mp (loopIns_pins (session ws ++ List.replicate n (0, 0, 1)) 0 resetF env)
    obtain ⟨a1, a2⟩ := session_eq ws resetF.spi a idle_reset ha
    have lb : b.length = n := by have := congrArg List.length hb; simpa using this
    have mb : ∀ i ∈ b, pinsOf i = (0, 0, 1) := by
      intro i hi
      have : pinsOf i ∈ b.map pinsOf := List.mem_map_of_mem hi
      rw [hb] at this
      exact (List.mem_replicate.mp this).2
    rw [e, spiRun_append]
    show _ ++ _ = _
    rw [a2, rest_eq b _ a1 mb, lb]
  have h := loop_eq (session ws ++ List.replicate n (0, 0, 1)) 0 resetF {} env holds_reset (Or.inl rfl)
  rw [key] at h
  exact ⟨h.1, fun k => by unfold rxOfR onPins onModel; rw [sm_eq h.2.1], irq_holds h.2.1, h.2.2⟩

-- a session is thousands of clocks, and the elaborator must not evaluate one
attribute [irreducible] onPins onModel

/-- The address and the value of a write. -/
def writeOf : HostOp → Option (BitVec 7 × Word)
  | .write a v => some (a, v)
  | .read _ => none

/-- The writes that load `fw` into machine `sm`: its program and its settings. -/
def loadW (sm : Nat) (fw : Firmware) : List (BitVec 7 × Word) := (loadOps sm fw).filterMap writeOf

/-- Writes to the TX FIFO of machine `sm`, one per word. -/
def txW (sm : Nat) (words : List Word) : List (BitVec 7 × Word) := words.map fun w => (Reg.txf sm, w)

/-- The register writes of a session: `ws` while every machine is off, `words` for the TX FIFO of
machine `sm`, the write that switches the machines of `mask` on, then the writes `after`. -/
def sessionW (ws : List (BitVec 7 × Word)) (sm : Nat) (words : List Word) (mask : Nat) (after : List (BitVec 7 × Word)) :
    List (BitVec 7 × Word) :=
  ws ++ txW sm words ++ [(Reg.ctrl, BitVec.ofNat 32 mask)] ++ after

/-- The session of one program: the program and its settings, words for the TX FIFO, the write that
switches the machine on, and more words. -/
def bootW (sm : Nat) (fw : Firmware) (words : List Word) (after : List Word := []) : List (BitVec 7 × Word) :=
  sessionW (loadW sm fw) sm words (1 <<< sm) (txW sm after)

end Rtl.Chip
