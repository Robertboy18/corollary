import Pio.Differences
import Pio.Programs
import Pio.Shipped
import Corollary.Axioms.Check

/-!
# How close is Corollary to the RP2040 PIO?

Sharing instruction words is only a start. `Pio/Spec.lean` models the RP2040 PIO from its datasheet.
`Pio.every` and `Pio.every_manual` compare the machines given matching pin inputs. `Pio/Verilog.lean`
takes the comparison to the output pins and MISO from reset, under the assumptions below.

* The machines: a program that is `Pio.Manual`, which is one without autopush and autopull, does the
  same on both as long as the host forces no instruction. Any other program does so as long as its
  run meets none of a few cases.
* The way in: a level at a pin takes another number of clocks to the machines of Corollary than to
  those of the RP2040. With the inputs of the chip (`Pio.chip_on_pins`) nothing is asked. With those
  of the RP2040, a program that looks at no pin does the same (`Pio.blind_on_pins`). One that looks
  only at inputs does the same if the inputs of the RP2040 change one clock earlier and don't bypass
  their synchronizers there (`Pio.inputs_on_pins`). Any other one does so as long as no machine
  looks at a pin just when that makes a difference (`Pio.every_on_pins`).

`Pio/Differences.lean` shows for each of these conditions that the two do differ without it.
`Pio/Programs.lean` has the theorem for a program given by its words, and `Pio/Shipped.lean` is
about the shipped images. `tools/pio_spec` runs the specification next to an emulator that others
wrote.

The last two commands fail the build if a module under `Pio/` isn't imported here, or if one of its
theorems depends on an axiom other than the three of Lean's logic and those that `bv_decide` adds
(see `Rtl.lean`).
-/

open Corollary.Axioms

run_cmd checkImports `Pio

run_cmd check `Pio [
    ``Pio.tick_eq, ``Pio.every, ``Pio.every_manual, ``Pio.Inlet.seen_after, ``Pio.clock_gpios, ``Pio.chip_on_pins, ``Pio.calm_chip_on_pins,
    ``Pio.prompt_chip_on_pins, ``Pio.every_on_pins, ``Pio.calm_on_pins, ``Pio.prompt_on_pins, ``Pio.blind_on_pins, ``Pio.inputs_on_pins,
    ``Pio.differs_autopull, ``Pio.differs_autopush, ``Pio.differs_irq, ``Pio.differs_clear, ``Pio.differs_room, ``Pio.differs_divider,
    ``Pio.differs_readback, ``Pio.differs_input, ``Pio.readback_on_pins, ``Pio.runsAlike, ``Pio.runsAlike_all, ``Pio.plain_steady,
    ``Pio.image_chip_on_pins, ``Pio.image_on_pins, ``Pio.image_inputs_on_pins, ``Pio.image_prompt_on_pins, ``Pio.shipped_pio, ``Pio.shipped_ready,
    ``Pio.shipped_listens, ``Pio.shipped_on_pins] (certificates := [`Rtl])
