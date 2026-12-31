import Corollary.Scenario
import Corollary.Programs.Uart

/-!
# Walking the register map

One long run in which the host touches everything that it can reach: every register is read, every
flag is raised and cleared, and a running machine is restarted. A second run does the same with the
fourth slot of the register map, where there is no machine.
-/

namespace Corollary

/-- Every path through the registers: FIFO overflow and underflow, the debug flags and how to clear
them, interrupts from the host, a restart in the middle of a byte, writes to the program counter,
executed instructions, the inverters, the CRC register, and the status registers. -/
def scHostRegs : Scenario :=
  let fw := Programs.uartTx 2
  let (ops0, t0) := loadFirmware 0 fw none 400 writeGap
  let instr := Reg.instrWord
  let acts : List HostAct :=
    -- who is there, and the values after reset
    [ .r Reg.id, .r Reg.version, .r (Reg.smExecCtrl 1), .r (Reg.smShiftCtrl 1), .r (Reg.smPinCtrl 1),
      .r (Reg.smClkdiv 1), .r (Reg.smInstr 0), .r (Reg.smAddr 0),
      .r (Reg.smCrcPoly 1), .r (Reg.smCrc 1) ] ++
    -- five pushes into a FIFO with room for four: the fifth sets the TX overflow flag
    ([0x11, 0x22, 0x33, 0x44, 0x55].map fun v => HostAct.w (Reg.txf 0) (BitVec.ofNat 32 v)) ++
    [ .r Reg.flevel, .r Reg.fstat, .r Reg.fdebug,
      -- a pop from an empty RX FIFO sets the RX underflow flag
      .r (Reg.rxf 2), .r Reg.fdebug,
      -- clear the two flags
      .w Reg.fdebug 0x00010100, .r Reg.fdebug,
      -- interrupts: raise some, read, clear a few, read
      .w Reg.irqForce 0xA5, .r Reg.irq, .w Reg.irq 0x0F, .r Reg.irq,
      -- the host drives pins with instructions on a machine that is off
      .w (Reg.smInstr 1) (instr (.set .pins 0x1F)), .w (Reg.smInstr 1) (instr (.set .pindirs 0x15)),
      .r Reg.gpioOut, .r Reg.gpioOe, .r Reg.gpioIn,
      .w Reg.gpioOutInv 0x0003, .w Reg.gpioOeInv 0x03, .r Reg.gpioOutInv, .r Reg.gpioOeInv,
      .w Reg.gpioOutInv 0, .w Reg.gpioOeInv 0,
      -- input inversion: GPIO_IN and the programs both see the pads inverted
      .w Reg.gpioInInv 0x18081, .r Reg.gpioInInv, .r Reg.gpioIn,
      .w (Reg.smInstr 1) (instr (.mov .x .none .pins)), .w (Reg.smInstr 1) (instr (.mov .isr .none .x)),
      .w (Reg.smInstr 1) (instr (.push false false 0)), .r (Reg.rxf 1), .w Reg.gpioInInv 0,
      -- the CRC register of machine 1, which is off, fed by one-bit shifts that the host executes:
      -- the CRC-32 polynomial, two bits through `in`, then the register to the pins and back
      .w (Reg.smCrcPoly 1) 0xEDB88320, .w (Reg.smShiftCtrl 1) 0x1400C, .w (Reg.smCrc 1) 0xFFFFFFFF,
      .w (Reg.smInstr 1) (instr (.set .x 1)), .w (Reg.smInstr 1) (instr (.in_ .x 1)),
      .w (Reg.smInstr 1) (instr (.in_ .null 1)), .w (Reg.smInstr 1) (instr (.in_ .x 2)),
      .r (Reg.smCrc 1), .r (Reg.smCrcPoly 1), .r (Reg.smShiftCtrl 1),
      .w (Reg.smPinCtrl 1) ({ outCount := 8 } : PinCtrl).toWord,
      .w (Reg.smInstr 1) (instr (.mov .pins .reverse .crc)), .r Reg.gpioOut,
      .w (Reg.smInstr 1) (instr (.mov .crc .invert .null)), .r (Reg.smCrc 1),
      .w (Reg.smInstr 1) (instr (.mov .x .none .crc)), .w (Reg.smInstr 1) (instr (.mov .pins .none .x)),
      .r Reg.gpioOut, .w (Reg.smInstr 1) (instr (.set .pins 0)),
      -- the shift counts in SMn_ADDR: five bits in, then three out of an OSR just filled
      .w (Reg.smInstr 1) (instr (.in_ .null 5)), .w (Reg.smInstr 1) (instr (.mov .osr .invert .null)),
      .w (Reg.smInstr 1) (instr (.out .null 3)), .r (Reg.smAddr 1),
      -- let the transmitter send what is in its queue, look at it, restart it in mid-frame
      .w Reg.ctrl 1, .pause 2000,
      .r (Reg.smExecCtrl 0), .r (Reg.smAddr 0),
      .w Reg.ctrl 0x0011, .pause 600,
      .w (Reg.smAddr 0) 2, .pause 600,
      .w Reg.ctrl 0x0100,
      .r (Reg.smExecCtrl 0), .r Reg.fstat, .r Reg.flevel, .r Reg.fdebug ]
  let (ops1, t) := schedule t0 acts
  { name := "host_regs", cycles := t + hostGap, host := ops0 ++ ops1, env := .stimulus [(0, 0x5A5A5)] }

/-- All registers of the fourth slot, which has no machine: read, written, and read again. The UART
transmitter is loaded, so that word 0 of the program memory isn't zero. -/
def scSlot3 : Scenario :=
  let fw := Programs.uartTx 2
  let (ops0, t0) := loadFirmware 0 fw none 400 writeGap
  let slot : List HostAct :=
    [ .r (Reg.smClkdiv 3), .r (Reg.smExecCtrl 3), .r (Reg.smShiftCtrl 3), .r (Reg.smAddr 3),
      .r (Reg.smInstr 3), .r (Reg.smPinCtrl 3), .r (Reg.smCrcPoly 3), .r (Reg.smCrc 3) ]
  let acts : List HostAct :=
    slot ++
    [ .w (Reg.smClkdiv 3) 0x1234, .w (Reg.smExecCtrl 3) 0x001FFFFF, .w (Reg.smShiftCtrl 3) 0x0001FFFF,
      .w (Reg.smAddr 3) 0x1F, .w (Reg.smInstr 3) 0xE01F, .w (Reg.smPinCtrl 3) 0xFFFFFFFF,
      .w (Reg.smCrcPoly 3) 0xFFFFFFFF, .w (Reg.smCrc 3) 0xFFFFFFFF, .w (Reg.txf 3) 0xDEADBEEF,
      .w Reg.ctrl 0xFF8 ] ++
    slot ++
    [ .r (Reg.rxf 3), .r Reg.ctrl, .r Reg.fstat, .r Reg.fdebug, .r Reg.flevel,
      .r Reg.gpioOut, .r Reg.gpioOe, .r Reg.irq ]
  let (ops1, t) := schedule t0 acts
  { name := "slot3", cycles := t + hostGap, host := ops0 ++ ops1,
    env := .stimulus [(0, BitVec.allOnes 20)] }

/-- The scenarios of this file, for `corollary emit`. -/
def hostRegsScenarios : List Scenario := [scHostRegs, scSlot3]

end Corollary
