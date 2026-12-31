import Rtl.Boot
import Corollary.Proofs.Spi

/-!
# SPI controller pins

These are theorems about the Verilog with the SPI program on it. `pins_spi` is about the images
`spi_cpha0` and `spi_cpha1` as `corollary emit` writes them, at divider 1 with SCK at a quarter of
the core clock, and about the same programs with the clock inverted for CPOL 1. After a reset the
host loads the program on machine 0 over its own SPI port, selects the target (`spiSelect` pulls
CS_n low), queues one byte, switches the machine on and leaves the port alone. What we look at is
the levels and the output enables of CS_n, MOSI, MISO and SCK (`uio[4..7]`).

`pins_spi_loopback_div2` is about what the controller receives. It's at divider 2, with MISO wired
to MOSI and no delay, and it looks at the RX FIFO inside the chip, not at a host read. At divider 1
such a loopback doesn't return the byte (`spi_loopback_div1_fails`): the input synchronizer is two
clocks late, and half an SCK period is two clocks.
-/

namespace Rtl.Chip
open Corollary Corollary.Proofs Corollary.Programs

-- the kernel evaluates the runs, and the elaborator must not try to
attribute [local irreducible] runCollect ChipState.step ChipState.hostWrite
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The writes that load the SPI controller in mode `2 * cpol + cpha` at divider 1 and pull CS_n
low. -/
def spiLoadW (cpol cpha : Bool) : List (BitVec 7 × Word) := loadW spiSm (spiMode cpol cpha 1 8) ++ [(Reg.smInstr spiSm, spiSelect)]

/-- The writes of a host that sends the byte `b`: those of `spiLoadW`, then `b` in the top of a
word, and the write that switches the machine on. -/
def spiW (cpol cpha : Bool) (b : BitVec 8) : List (BitVec 7 × Word) :=
  sessionW (spiLoadW cpol cpha) spiSm [b.setWidth 32 <<< 24] (1 <<< spiSm) []

/-- In the session `spiW` the RTL pins show the load and then the run of the model from
`spiSelectedStart`. -/
theorem spi_run (cpol cpha : Bool) (b : BitVec 8) :
    Boots (spiLoadW cpol cpha) (spiSelected cpol cpha 1) ∧ (onPins (spiW cpol cpha b) 53 spiEnv).1 =
      outsBefore (spiLoadW cpol cpha) 1 (spiSelected cpol cpha 1).outputs ++
        (runCollect (spiSelectedStart cpol cpha 1 b) spiEnv (spiCycles 1)).1 := by
  have hb : ∀ cpol cpha, Boots (spiLoadW cpol cpha) (spiSelected cpol cpha 1) := fun cpol cpha =>
    ⟨by revert cpol cpha; decide +kernel, by revert cpol cpha; decide +kernel⟩
  have hm : ∀ cpol cpha : Bool, ∀ b : BitVec 8, blindTwice (spiSelectedStart cpol cpha 1 b) = true := by decide +kernel
  exact ⟨hb cpol cpha, (onPins_loop (hb cpol cpha) (sm := spiSm) (by decide) [b.setWidth 32 <<< 24] (1 <<< spiSm) 53 [(spiMosi, spiMiso)]
    (S := spiSelectedStart cpol cpha 1 b) (ready_eq 0 1 _ (atRest_iff.mp (hb cpol cpha).rest).1)
    (settles_blind (hm cpol cpha b) _ _ _)).1⟩

/-- **One byte at the pins in all four SPI modes**, with MISO wired to MOSI. Modes 0 and 1 are the
emitted images, modes 2 and 3 the same with SCK inverted at the pad. The theorem covers the 56
clocks from the one in which the machine is switched on. The chip drives CS_n low, drives MOSI and
SCK, and leaves MISO alone. SCK has eight sampling edges, MOSI at them is `b`, the most significant
bit first, and SCK begins and ends at the level `cpol`. What CS_n does before that is `pins_spi_cs`. -/
theorem pins_spi (cpol cpha : Bool) (b : BitVec 8) :
    SpiSends cpol cpha b ((onPins (spiW cpol cpha b) 53 spiEnv).1.drop (onClock (spiLoadW cpol cpha) 1)) := by
  obtain ⟨hb, h⟩ := spi_run cpol cpha b
  rw [h, List.drop_left' (hb.length 1 _)]
  exact spi_selected_div1 cpol cpha b

/-- CS_n in that session, clock by clock from reset. It's high impedance until the write that
switches its driver on (the eighth in mode 0, one later for CPOL 1 and one later for CPHA 1), then
high for the time of three writes, and low from the select write to the end. -/
theorem pins_spi_cs (cpol cpha : Bool) (b : BitVec 8) : (onPins (spiW cpol cpha b) 53 spiEnv).1.map (pinDrive spiCs) =
    List.replicate (326 * (8 + cpol.toNat + cpha.toNat) - 2) none ++ List.replicate 978 (some true) ++ List.replicate 707 (some false) := by
  have ho : ∀ cpol cpha : Bool, Lanes.squash (Lanes.mapRuns (pinDrive spiCs) (bootRuns (spiLoadW cpol cpha) ++
      [(326 * 1 + 323, (spiSelected cpol cpha 1).outputs)])) =
        Lanes.squash [(326 * (8 + cpol.toNat + cpha.toNat) - 2, none), (978, some true), (651, some false)] := by decide +kernel
  rw [(spi_run cpol cpha b).2, List.map_append]
  have h2 : (runCollect (spiSelectedStart cpol cpha 1 b) spiEnv (spiCycles 1)).1.map (pinDrive spiCs) = List.replicate 56 (some false) := by
    rw [List.eq_replicate_iff]
    refine ⟨by rw [List.length_map, length_runCollect]; rfl, fun x hx => ?_⟩
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
    exact ((spi_selected_div1 cpol cpha b).pins o ho).1
  rw [h2, outsBefore_map _ (ho cpol cpha)]
  simp only [Lanes.expand_cons, Lanes.expand_nil, List.append_nil, List.append_assoc, List.replicate_append_replicate]

/-- **What the controller receives at divider 2**, in all four modes, with MISO wired to MOSI. MOSI
at the eight sampling edges of SCK is `b`, and the RX FIFO holds `b` once, in the low bits of a
word. This isn't an emitted image, since those run at divider 1. -/
theorem pins_spi_loopback_div2 (cpol cpha : Bool) (b : BitVec 8) :
    let run := onPins (bootW spiSm (spiMode cpol cpha 2 8) [b.setWidth 32 <<< 24]) 97 spiEnv
    let outs := run.1.drop (onClock (loadW spiSm (spiMode cpol cpha 2 8)) 1)
    sampleAtEdges (sampleLevel cpol cpha) cpol (pinTrace outs spiSck) (pinTrace outs spiMosi) = msbBits b ∧
      rxOfR run.2.1.chip spiSm = [b.setWidth 32] := by
  have hb : ∀ cpol cpha, Boots (loadW spiSm (spiMode cpol cpha 2 8)) (loaded spiSm (spiMode cpol cpha 2 8)) := fun cpol cpha =>
    ⟨by revert cpol cpha; decide +kernel, by revert cpol cpha; decide +kernel⟩
  have hm : ∀ cpol cpha : Bool, ∀ b : BitVec 8, blindTwice (spiModeStart cpol cpha 2 b) = true := by decide +kernel
  have h := onPins_loop (hb cpol cpha) (sm := spiSm) (by decide) [b.setWidth 32 <<< 24] (1 <<< spiSm) 97 [(spiMosi, spiMiso)]
    (S := spiModeStart cpol cpha 2 b) (ready_eq 0 1 _ (atRest_iff.mp (hb cpol cpha).rest).1) (settles_blind (hm cpol cpha b) _ _ _)
  intro run outs
  refine ⟨?_, (h.2.1 spiSm).trans (spi_modes_loopback cpol cpha b)⟩
  rw [show outs = _ from congrArg (List.drop _) h.1, List.drop_left' (by exact (hb cpol cpha).length 1 _)]
  exact congrArg (·.1) (spi_modes_mosi_bits cpol cpha b)

end Rtl.Chip
