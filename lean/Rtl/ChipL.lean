import Rtl.ChipK
set_option linter.all false

/-!
# Writing several registers over SPI

To load a program a host writes a dozen registers or more, one frame after the other. `session` is
the waveform of such a list, and `pins_run` says what the chip does with it from reset: its output
pins are those of the model that is given the same writes, whatever the other input pins do. So a
theorem about the model can start at the chip’s pins.
-/

namespace Rtl.Chip
open Corollary Corollary.Proofs Corollary.Programs

/-- SCK, MOSI and CS_n, which are the pins `ui_in[0]`, `ui_in[1]` and `ui_in[2]`. -/
def hostPins (p : Pins) : BitVec 1 × BitVec 1 × BitVec 1 :=
  (p.ui_in.extractLsb' 0 1, p.ui_in.extractLsb' 1 1, p.ui_in.extractLsb' 2 1)

/-- The inputs of the SPI port in each clock of a run of the whole chip with the input pins `ps`. -/
def spiIns : List Pins → Full → List Spi.In
  | [], _ => []
  | p :: ps, f => spiIn p f :: spiIns ps (fullStep p f)

/-- The SPI port gets the levels on SCK, MOSI and CS_n. -/
theorem spiIns_pins : ∀ (ps : List Pins) (f : Full), (spiIns ps f).map pinsOf = ps.map hostPins
  | [], _ => rfl
  | p :: ps, f => by
      show pinsOf (spiIn p f) :: (spiIns ps (fullStep p f)).map pinsOf = hostPins p :: ps.map hostPins
      rw [spiIns_pins ps]; rfl

/-- What the port asks for inside the chip is what it asks for by itself. -/
theorem opsF_eq : ∀ (ps : List Pins) (f : Full), opsF ps f = (spiRun (spiIns ps f) f.spi).1
  | [], _ => rfl
  | p :: ps, f => by
      show opOf f.spi :: opsF ps (fullStep p f) =
        opOf f.spi :: (spiRun (spiIns ps (fullStep p f)) (Spi.next (spiIn p f) f.spi)).1
      rw [opsF_eq ps]; rfl

/-- The waveform of a list of register writes, one frame after the other. -/
def session (ws : List (BitVec 7 × Word)) : List (BitVec 1 × BitVec 1 × BitVec 1) := ws.flatMap fun w => writeFrame w.1 w.2

/-- What the port asks for during that waveform. -/
def sessionOps (ws : List (BitVec 7 × Word)) : List (Option HostOp) :=
  ws.flatMap fun w => List.replicate 322 none ++ [some (.write w.1 w.2)] ++ [none, none, none]

/-- From the waveform of a list of register writes the SPI port gets exactly these writes, and it's
idle again at the end. This is `frame_eq` for one frame after the other. -/
theorem session_eq : ∀ (ws : List (BitVec 7 × Word)) (r : Spi.Regs) (is : List Spi.In), Idle r → is.map pinsOf = session ws →
    Idle (spiRun is r).2 ∧ (spiRun is r).1 = sessionOps ws
  | [], r, is, h, hp => by
      obtain rfl := List.map_eq_nil_iff.mp hp
      exact ⟨h, rfl⟩
  | w :: ws, r, is, h, hp => by
      obtain ⟨p, q, rfl, hp, hq⟩ := List.map_eq_append_iff.mp (show is.map pinsOf = writeFrame w.1 w.2 ++ session ws from hp)
      obtain ⟨a1, a2⟩ := frame_eq w.1 w.2 r h p hp
      obtain ⟨b1, b2⟩ := session_eq ws _ q a1 hq
      rw [spiRun_append]
      refine ⟨b1, ?_⟩
      show _ ++ _ = _ ++ sessionOps ws
      rw [a2, b2]

/-- With CS_n high and SCK low the port asks for nothing. -/
theorem rest_eq : ∀ (is : List Spi.In) (r : Spi.Regs), Idle r → (∀ i ∈ is, pinsOf i = (0, 0, 1)) →
    (spiRun is r).1 = List.replicate is.length none
  | [], _, _, _ => rfl
  | i :: is, r, h, hp => by
      obtain ⟨⟨m, hs⟩, r0, w0⟩ := h
      have hi := hp i (List.mem_cons_self ..)
      have s1 := (hs.step hi).to (s' := 0#2) (d' := 0#1) (c' := 3#2) (by decide) (by decide) rfl (by decide)
      have h1 := spi_off i _ (by rw [hs.cs]; decide)
      show opOf r :: (spiRun is (Spi.next i r)).1 = none :: List.replicate is.length none
      rw [opOf_none r r0 w0, rest_eq is _ ⟨⟨_, s1⟩, h1.2.1, h1.2.2⟩ (fun j hj => hp j (List.mem_cons_of_mem _ hj))]

/-- After a reset the port is at rest. -/
theorem idle_reset : Idle Spi.reset := ⟨⟨_, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- What the chip decodes from reset, if the pins carry a session and are left alone after it. -/
theorem ops_of_pins (ws : List (BitVec 7 × Word)) (n : Nat) (ps : List Pins)
    (hp : ps.map hostPins = session ws ++ List.replicate n (0, 0, 1)) :
    opsF ps resetF = sessionOps ws ++ List.replicate n none := by
  rw [opsF_eq]
  obtain ⟨a, b, e, ha, hb⟩ := List.map_eq_append_iff.mp ((spiIns_pins ps resetF).trans hp)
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

/-- **Register writes on the SPI pins.** From reset, SCK, MOSI and CS_n carry the waveform of the
writes `ws`, followed by `n` clocks of rest. Then the output pins of the complete chip are those of
the model that is given these writes, whatever is on the other pins. -/
theorem pins_run (ws : List (BitVec 7 × Word)) (n : Nat) (ps : List Pins)
    (hp : ps.map hostPins = session ws ++ List.replicate n (0, 0, 1)) :
    (runF ps resetF).1 = (runS ((ps.map padsP).zip (sessionOps ws ++ List.replicate n none)) {}).1 := by
  rw [full_run_reset, ops_of_pins ws n ps hp]

end Rtl.Chip
