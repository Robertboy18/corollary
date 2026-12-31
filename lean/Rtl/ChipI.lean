import Rtl.ChipF
import Rtl.Spi
set_option linter.all false

/-!
# Including the SPI port

So far the host's operations came from outside. This file adds the SPI port, so that nothing enters
the chip but the levels on its input pins. `full_run_reset` is the main theorem about the Verilog:
from reset, for every sequence of levels on the input pins, the output pins are the model's in every
clock. The model is given the operations that the SPI port decodes from the same pins. What those
are for a given waveform is the subject of `Rtl.ChipJ` to `Rtl.ChipL`. MISO isn't among these
outputs and has its own theorems in `Rtl.ChipN` to `Rtl.ChipP`.
-/

namespace Rtl.Chip
open Corollary

/-- All registers of the chip: the core and the SPI port. -/
structure Full where
  chip : Regs
  spi : Spi.Regs

/-- The chip's input pins in one clock. -/
structure Pins where
  ui_in : BitVec 8
  uio_in : BitVec 8
  ena : BitVec 1 := 1

/-- What the core gets: the pins, and what the SPI port holds in its registers. -/
def extS (p : Pins) (s : Spi.Regs) : Ext :=
  let i : Spi.In := ⟨0, 0, 0, 0⟩
  { ui_in := p.ui_in, uio_in := p.uio_in, ena := p.ena, addr := Spi.out_addr i s, miso := Spi.out_miso i s
    rd := Spi.out_rd_strobe i s, wdata := Spi.out_wdata i s, wr := Spi.out_wr_strobe i s }

/-- What the SPI port gets: its three pins, and the word for a read. -/
def spiIn (p : Pins) (f : Full) : Spi.In :=
  let t := (wires (extS p f.spi) f.chip).top
  { sck := Top.out_u_spi_sck t f.chip.top, mosi := Top.out_u_spi_mosi t f.chip.top, cs_n := Top.out_u_spi_cs_n t f.chip.top
    rdata := Top.out_u_spi_rdata t f.chip.top }

/-- One clock of the complete chip. -/
def fullStep (p : Pins) (f : Full) : Full := { chip := stepR (extS p f.spi) f.chip, spi := Spi.next (spiIn p f) f.spi }

/-- The complete chip after a reset. -/
def resetF : Full := { chip := resetR, spi := Spi.reset }

/-- The host operation that the SPI port's registers hold. -/
def opOf (s : Spi.Regs) : Option HostOp :=
  if s.wr_strobe = 1#1 then some (.write s.addr s.wdata) else if s.rd_strobe = 1#1 then some (.read s.addr) else none

/-- The pad levels, numbered as in the model. -/
def padsP (p : Pins) : BitVec 20 := p.ui_in.extractLsb' 3 5 ++ 0#7 ++ p.uio_in

/-- The SPI port never asks for a read and a write in the same clock. -/
theorem one_strobe (i : Spi.In) (r : Spi.Regs) :
    (Spi.next i r).rd_strobe = 0#1 ∨ (Spi.next i r).wr_strobe = 0#1 := by
  unfold Spi.next
  simp only [rtl_net]
  bv_decide

/-- The SPI port asks for at most one of a read and a write. -/
def OneOp (s : Spi.Regs) : Prop := s.rd_strobe = 0#1 ∨ s.wr_strobe = 0#1

/-- **One clock of the complete chip, for any levels on the input pins**, is a step of the model
with the operation that the SPI port holds. -/
theorem full_clock (p : Pins) (f : Full) (st : ChipState) (h : Holds f.chip st) (ho : OneOp f.spi) :
    Holds (fullStep p f).chip (st.step (padsP p) (opOf f.spi)).1 ∧ OneOp (fullStep p f).spi := by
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
  · constructor
    · show (padsP p).extractLsb' 0 8 = p.uio_in
      unfold padsP; generalize p.ui_in = a; generalize p.uio_in = c; bv_decide
    · show (padsP p).extractLsb' 15 5 = p.ui_in.extractLsb' 3 5
      unfold padsP; generalize p.ui_in = a; generalize p.uio_in = c; bv_decide

/-- The output pins of the complete chip on every clock, and its registers at the end. -/
def runF : List Pins → Full → List ChipOut × Full
  | [], f => ([], f)
  | p :: ps, f => let r := runF ps (fullStep p f); (outR f.chip :: r.1, r.2)

/-- What the SPI port asks the register file for in each clock of a run with the input pins `ps`: a
read, a write or nothing. -/
def opsF : List Pins → Full → List (Option HostOp)
  | [], _ => []
  | p :: ps, f => opOf f.spi :: opsF ps (fullStep p f)

/-- The model, driven by pad levels and operations. -/
def runS : List (BitVec 20 × Option HostOp) → ChipState → List ChipOut × ChipState
  | [], st => ([], st)
  | q :: qs, st => let r := runS qs (st.step q.1 q.2).1; (st.outputs :: r.1, r.2)

/-- **The complete chip is the model, for every sequence of levels on the input pins.** `uio_out`,
`uio_oe` and `uo_out[7:1]` are the model's on every clock, with the operations that the SPI port
decodes, and at the end the registers hold the model's state. -/
theorem full_run : ∀ (ps : List Pins) (f : Full) (st : ChipState), Holds f.chip st → OneOp f.spi →
    (runF ps f).1 = (runS ((ps.map padsP).zip (opsF ps f)) st).1 ∧
    Holds (runF ps f).2.chip (runS ((ps.map padsP).zip (opsF ps f)) st).2
  | [], _, _, h, _ => ⟨rfl, h⟩
  | p :: ps, f, st, h, ho => by
      obtain ⟨h1, h2⟩ := full_clock p f st h ho
      have ih := full_run ps _ _ h1 h2
      unfold runF opsF; dsimp only [List.map, List.zip, List.zipWith]
      unfold runS; dsimp only
      rw [outputs_eq _ _ h]; exact ⟨congrArg (st.outputs :: ·) ih.1, ih.2⟩

/-- **From reset, the complete chip is the model, for every sequence of levels on the input pins**,
with nothing left to assume. As in `full_run`, that's every output but MISO, and the model gets the
operations that the SPI port decodes. -/
theorem full_run_reset (ps : List Pins) :
    (runF ps resetF).1 = (runS ((ps.map padsP).zip (opsF ps resetF)) {}).1 :=
  (full_run ps resetF {} holds_reset (Or.inl rfl)).1

end Rtl.Chip
