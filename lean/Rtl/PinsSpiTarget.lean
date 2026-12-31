import Rtl.Boot
import Corollary.Proofs.Spi

/-!
# SPI target pins

Here the chip is on both ends of an SPI bus. The image `spi_target`, as `corollary emit` writes it,
runs at divider 1 on machine 1 and the bottom Pmod row, `uio[4..7]`. Its controller is `spi_cpha0`
at divider 4, with SCK at a sixteenth of the core clock, on machine 0 of the same chip and the top
row. `Firmware.at` moves it above the target in the program memory. Each signal is wired to the same
position of the other row, without delay.

After a reset the host loads both programs over the SPI port, queues a byte for the target, and
switches both machines on in one write. Then it selects the target with an instruction for the
controller's machine, sends the controller its byte, and deselects the target. What we look at is
the RX FIFOs of both machines inside the chip at the end, not a host read, and SCK and MISO at the
pins.
-/

namespace Rtl.Chip
open Corollary Corollary.Proofs Corollary.Programs

-- the kernel evaluates the runs, and the elaborator must not try to
attribute [local irreducible] ChipState.step ChipState.hostWrite
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- one evaluation at a time, so that their memory does not add up
set_option Elab.async false

/-- The writes that load the SPI target and, above it, the controller that talks to it. -/
def spiTargetLoadW : List (BitVec 7 × Word) := loadW spiTargetSm (spiTarget 1) ++ loadW spiSm (spiLinkController 4)

/-- The writes of the session: the SPI target has the byte `b`, and its controller sends `a`. -/
def spiTargetW (a b : BitVec 8) : List (BitVec 7 × Word) :=
  sessionW spiTargetLoadW spiTargetSm [b.setWidth 32 <<< 24] ((1 <<< spiSm) ||| (1 <<< spiTargetSm))
    [(Reg.smInstr spiSm, spiSelect), (Reg.txf spiSm, a.setWidth 32 <<< 24), (Reg.smInstr spiSm, spiDeselect)]

/-- **One byte each way at the pins, with the emitted image.** The controller sends any byte `a`,
and the target has `a` rotated left by one bit, so every byte travels in each direction. The target
has received `a` and the controller the byte of the target, once each. From the clock in which the
machines are switched on, MISO at the rising edges of SCK is the byte of the target, the most
significant bit first, and MISO changes only while SCK is low. In the last clock the target has let
go of MISO. -/
theorem pins_spi_target (a : BitVec 8) :
    let run := onPins (spiTargetW a (a.rotateLeft 1)) 40 (.loopback spiLinkWires)
    let outs := run.1.drop (onClock spiTargetLoadW 1)
    let sck := outs.map (drivenLevel · (spiSckAt spiLinkRow))
    let miso := outs.map (drivenLevel · spiTargetMiso)
    rxOfR run.2.1.chip spiTargetSm = [a.setWidth 32] ∧ rxOfR run.2.1.chip spiSm = [(a.rotateLeft 1).setWidth 32] ∧
      sampleAtRises sck miso = msbBits (a.rotateLeft 1) ∧ changesWhileLow sck miso = true ∧
      outs.getLast?.map (pinDrive spiTargetMiso) = some none := by
  have hb : Boots spiTargetLoadW (loadedAll [(spiTargetSm, spiTarget 1), (spiSm, spiLinkController 4)]) :=
    ⟨by decide +kernel, by decide +kernel⟩
  obtain ⟨r, st', h1, h2, -, h3⟩ := onPins_all (w := 8) hb (1 : Fin 3) [fun a => (a.rotateLeft 1).setWidth 32 <<< 24] 3
    [.exec 0 spiSelect, .push 0 fun a => a.setWidth 32 <<< 24, .exec 0 spiDeselect] 40
    (env := fun _ => .loopback spiLinkWires) (env' := fun _ => .loopback spiLinkWires)
    (fun _ => beside_loopback (fun _ _ => rfl) _ _ _) (fun _ => rfl) (peer := .loop spiLinkWires) (fun _ => rfl)
    (segs := Lanes.still 8 (3 + (326 * 3 + 40)))
    (P := fun a r st _ => ((st.sm spiTargetSm).rx.data, (st.sm spiSm).rx.data,
        Lanes.edgesOf true (fun x => drivenLevel x.1 (spiSckAt spiLinkRow)) (fun x => drivenLevel x.1 spiTargetMiso) r false,
        Lanes.stepsOf (fun x y : Bool × Bool => x.2 == y.2 || (!x.1 && !y.1)) (false, false)
          (Lanes.mapRuns (fun x => (drivenLevel x.1 (spiSckAt spiLinkRow), drivenLevel x.1 spiTargetMiso)) r),
        (Lanes.expand (Lanes.mapRuns (fun x => pinDrive spiTargetMiso x.1) r).reverse).head?) ==
      ([a.setWidth 32], [(a.rotateLeft 1).setWidth 32], msbBits (a.rotateLeft 1), true, some none))
    (by decide +kernel) a
  have h3 := eq_of_beq h3
  simp only [Prod.mk.injEq] at h3
  obtain ⟨h4, h5, h6, h7, h8⟩ := h3
  intro run outs sck miso
  have ho : outs = (Lanes.expand r).map (·.1) := by
    rw [show outs = _ from congrArg (List.drop _) h1, List.drop_left' (by exact hb.length 1 _)]
  refine ⟨(h2 1).trans h4, (h2 0).trans h5, ?_, ?_, ?_⟩
  · simp only [sck, miso, ho, List.map_map]
    rw [← h6, ← Lanes.sampleAtRises_expand, ← Lanes.map_expand, ← Lanes.map_expand]; rfl
  · simp only [sck, miso, ho, List.map_map]
    exact changesWhileLow_expand h7
  · rw [ho, ← h8, ← Lanes.getLast?_expand, ← Lanes.map_expand, List.getLast?_map, List.getLast?_map, Option.map_map]; rfl

end Rtl.Chip
