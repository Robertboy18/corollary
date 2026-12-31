import Wave.Player
import Corollary.Scenario
open Lean Corollary Rtl.Chip Wave.Player

/-! Export both proved `lean/Wave/Player.lean` programs for `replay.py`, including the image for the host driver, the register writes that load it into machine 0
and switch it on, the register that takes the words, the clocks from one word to the next, the clock after the switch on in which the first level is on the pins, and how long a level lasts.

    cd lean && lake build Wave && lake env lean ../tools/draw/replay/Player.lean > ../tools/draw/replay/player.json -/

def said (name : String) (fw : Programs.Firmware) (D L : Nat) : String × Json :=
  (name, Json.mkObj [("image", fw.toJson name), ("writes", toJson ((loadW 0 fw).map fun w => #[w.1.toNat, w.2.toNat])), ("switch on", toJson #[Reg.ctrl.toNat, 1]),
    ("fifo", (Reg.txf 0).toNat), ("word every", 352), ("first", first D L), ("step", D * L)])

#eval IO.println (Json.mkObj [said "player" one 1 11, said "player8" eight 8 11]).pretty
