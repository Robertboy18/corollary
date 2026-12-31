import Corollary.Scenario
import Corollary.Programs.I2c
import Corollary.Programs.I2cSniff

/-!
# Simulating I2C

`i2c` and `i2c_fast` write two bytes to our model of a device and read two back after a repeated
START, at divider 2: once with the program of the pico-examples on GPIO 5 and 6, and once with the
fast mode program on the Pmod pins.

`i2c_sniff` has `i2c_fast` on machine 1 and the sniffer on machine 0, loaded above it, on the same
two pins. The controller writes a byte, sends a repeated START and reads a byte. The host takes the
sniffer's words while the transfer runs, and the controller's own bytes at the end. So the Verilog
has to read the bus in the same way as the model, clock for clock.
-/

namespace Corollary

open Programs

/-- Writes two bytes to address 0x42, then reads two after a repeated START, with the controller
`fw` on machine 1. After the STOP the bus rests for `free` entries of the table. -/
def i2cScenario (name : String) (fw : Firmware) (sda scl free : Nat) : Scenario :=
  let sm := i2cSm
  let (ops, t) := loadFirmware sm fw none 400 hostGap
  let ops := ops ++ [enableOp (1 <<< sm) t]
  let t := t + hostGap
  let addr : BitVec 8 := 0x42
  let txWords : List Word :=
    i2cStartSeq ++ [i2cData (addr <<< 1) false true,
                    i2cData 0x12 false true, i2cData 0x34 true true] ++
    i2cRestartSeq ++ [i2cData ((addr <<< 1) ||| 1) false true,
                      i2cData 0xFF false false, i2cData 0xFF true true] ++
    i2cStopSeq 1 free
  -- The TX FIFO has room for four words, and the machine takes at most about 32 * 9 * div clocks
  -- for each. A push every 2 * hostGap clocks neither overflows it nor keeps it waiting for long.
  let pushes := txWords.zipIdx.map fun (w, i) => (t + i * 2 * hostGap, HostOp.write (Reg.txf sm) w)
  let t := t + txWords.length * 2 * hostGap + 6 * 9 * 32 * 2 + 400
  let reads := (List.range 5).map (fun i => (t + i * hostGap, HostOp.read (Reg.rxf sm))) ++
    [(t + 5 * hostGap, .read Reg.fstat), (t + 6 * hostGap, .read Reg.irq)]
  { name, cycles := t + 7 * hostGap + 10, host := ops ++ pushes ++ reads,
    env := .i2cSlave { sda, scl, readData := [0xA5, 0x3C] } }

/-- The program of the pico-examples at divider 2 (390.6 kHz at 25 MHz). -/
def scI2c : Scenario := i2cScenario "i2c" (i2c 2) i2cSda i2cScl 1

/-- The fast mode program at divider 2 on the Pmod pins. -/
def scI2cFast : Scenario := i2cScenario "i2c_fast" (i2cFast 2) i2cFastSda i2cFastScl 2

/-- The fast mode controller and the sniffer on the same bus. -/
def scI2cSniff : Scenario :=
  let master := i2cFast 2
  let (ops0, t0) := loadFirmware i2cSm master none 400 writeGap
  let (ops1, t1) := loadFirmware i2cSniffSm (i2cSniff.at master.words.length) none t0 writeGap
  let tx (ws : List Word) : List HostAct := ws.map (HostAct.w (Reg.txf i2cSm))
  let sniffed (n : Nat) : List HostAct := List.replicate n (.r (Reg.rxf i2cSniffSm))
  let addr : BitVec 8 := 0x42
  -- a byte takes 9 * 64 core clocks at divider 2
  let acts : List HostAct :=
    [ .w Reg.ctrl (BitVec.ofNat 32 ((1 <<< i2cSm) ||| (1 <<< i2cSniffSm))) ] ++
    tx (i2cStartSeq ++ [i2cData (addr <<< 1) false true, i2cData 0x12 false true]) ++
    [ .pause 900 ] ++ sniffed 2 ++
    tx (i2cRestartSeq ++ [i2cData ((addr <<< 1) ||| 1) false true, i2cData 0xFF true true]) ++
    [ .pause 900 ] ++ sniffed 3 ++
    tx (i2cStopSeq 1 2) ++ [ .pause 200 ] ++ sniffed 1 ++
    List.replicate 4 (.r (Reg.rxf i2cSm)) ++ [ .r Reg.fstat, .r Reg.fdebug, .r Reg.irq ]
  let (ops2, t) := schedule t1 acts
  { name := "i2c_sniff", cycles := t + hostGap, host := ops0 ++ ops1 ++ ops2,
    env := .i2cSlave { sda := i2cFastSda, scl := i2cFastScl, readData := [0xA5] } }

/-- The scenarios of this file, for `corollary emit`. -/
def i2cScenarios : List Scenario := [scI2c, scI2cFast, scI2cSniff]

end Corollary
