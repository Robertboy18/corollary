import Corollary.Proofs.I2c
import Corollary.Programs.I2cSniff

/-!
# Checking what the I2C sniffer reports

A sniffer listens on a bus that others are using and tells you what they said. Here `i2c_fast` on
machine 1 talks to the target model at divider 2, and the sniffer of `Corollary.Programs.I2cSniff`
runs on machine 0 at divider 1, loaded above it in the same program memory and listening on the same
two pins. The sniffer drives nothing. `i2cSniffEvent` turns the words that it pushes into bytes and
STOPs.

* `i2c_sniff_write`: for every byte, writing it is reported as the address byte 0x84 with an
  acknowledge, the byte with an acknowledge, STOP.
* `i2c_sniff_read`: for every byte that the target holds, reading it is reported as 0x85 with an
  acknowledge, the byte without one (that's how the controller ends a read), STOP.
* `i2c_sniff_restart`: for every first byte, a transfer with a repeated START is reported as that
  byte, the marker for the repeated START, 0x84, STOP.

Each of them also says that the transfer went the same way as without a sniffer: what the target
received and what is in the controller's RX FIFO.

This is one transfer from reset for each value of the byte, with at most four words from the sniffer
so that its RX FIFO never fills up, and a target that changes SDA only when SCL falls. Lean's kernel
runs the packed chip model. The scenario `i2c_sniff` compares a longer transfer on the Verilog.
-/

namespace Corollary.Proofs

open Programs

-- the kernel evaluates the runs, and the elaborator must not try to
attribute [local irreducible] runFeed ChipState.step ChipState.hostWrite
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- one evaluation at a time, so that their memory does not add up
set_option Elab.async false

/-- The chip with the controller and the sniffer loaded and switched on. -/
def i2cSniffStart : ChipState :=
  let st := loadedAll [(i2cSm, fastI2c.fw 2), (i2cSniffSm, i2cSniff.at i2cFastProgram.lines.length)]
  enable st ((1 <<< i2cSm) ||| (1 <<< i2cSniffSm))

/-- Send `words` and return what the sniffer reported, the bytes that the target received, and the
controller's RX FIFO. -/
def i2cSniffRun (words : List Word) (readData : List (BitVec 8)) :
    List I2cEvent × List Nat × List Word :=
  let (_, st, env) := runFeed i2cSniffStart i2cSm words (fastI2c.env readData) 1700
  ((st.sm i2cSniffSm).rx.data.map i2cSniffEvent, ((slaveOf env).map I2cSlave.received).getD [],
    (st.sm i2cSm).rx.data)

/-- `i2cSniffRun` for every byte, from one evaluation over all of them. Every `ws b` has `L`
words. -/
theorem i2cSniffRun_of_check {L : Nat} {ws : BitVec 8 → List Word} {rs : List (BitVec 8 → BitVec 8)}
    (R : BitVec 8 → List I2cEvent × List Nat × List Word)
    (h : Lanes.check (2 ^ 8) i2cSniffStart (fun _ => []) (fun _ => 1700) (Lanes.still 8 1700)
      (Lanes.feeds i2cSniffStart 1 ws [L] (fastI2c.peer rs)) (List.range (2 ^ 8))
      (fun a _ x => ((x.st.sm i2cSniffSm).rx.data.map i2cSniffEvent, ((slaveOf x.env).map I2cSlave.received).getD [],
        (x.st.sm i2cSm).rx.data) == R (BitVec.ofNat 8 a)) = true) (b : BitVec 8) :
    i2cSniffRun (ws b) (rs.map (· b)) = R b := by
  obtain ⟨_, -, -, h⟩ := Lanes.feed_all (N := fun _ => 1700) (sched := fun _ => []) (P := fun (b : BitVec 8) _ st env =>
      ((st.sm i2cSniffSm).rx.data.map i2cSniffEvent, ((slaveOf env).map I2cSlave.received).getD [],
        (st.sm i2cSm).rx.data) == R b) (by decide +kernel) h (fastI2c.peer_at (by decide) rs _) b
  exact eq_of_beq h

/-- **Every byte written is reported**, with the address before it and the STOP after it. -/
theorem i2c_sniff_write :
    ∀ data : BitVec 8, i2cSniffRun (i2cWriteWords fastI2c data) [] =
      ([.byte 0x84 false, .byte data false, .stop], [0x84, data.toNat], [0x84, data.setWidth 32]) :=
  i2cSniffRun_of_check (L := (i2cWriteWords fastI2c 0).length) (ws := i2cWriteWords fastI2c) (rs := [])
    (fun data => ([.byte 0x84 false, .byte data false, .stop], [0x84, data.toNat], [0x84, data.setWidth 32]))
    (by decide +kernel)

/-- **Every byte read is reported**, without an acknowledge, which is how the controller ends a
read. -/
theorem i2c_sniff_read :
    ∀ v : BitVec 8, i2cSniffRun (i2cReadWords fastI2c) [v] =
      ([.byte 0x85 false, .byte v true, .stop], [0x85], [0x85, v.setWidth 32]) :=
  i2cSniffRun_of_check (L := (i2cReadWords fastI2c).length) (ws := fun _ => i2cReadWords fastI2c) (rs := [fun v => v])
    (fun v => ([.byte 0x85 false, .byte v true, .stop], [0x85], [0x85, v.setWidth 32])) (by decide +kernel)

/-- START, the byte `b`, a repeated START, address 0x42 for a write, STOP. -/
def i2cRestartWords (b : BitVec 8) : List Word :=
  fastI2c.startSeq ++ [i2cData b false true] ++ fastI2c.restartSeq ++ [i2cAddrW] ++ fastI2c.stopSeq

/-- **A repeated START is reported** between the two bytes that it separates. -/
theorem i2c_sniff_restart :
    ∀ b : BitVec 8, i2cSniffRun (i2cRestartWords b) [] =
      ([.byte b false, .restart, .byte 0x84 false, .stop], [b.toNat, 0x84],
       [b.setWidth 32, 0x84]) :=
  i2cSniffRun_of_check (L := (i2cRestartWords 0).length) (ws := i2cRestartWords) (rs := [])
    (fun b => ([.byte b false, .restart, .byte 0x84 false, .stop], [b.toNat, 0x84], [b.setWidth 32, 0x84]))
    (by decide +kernel)

end Corollary.Proofs
