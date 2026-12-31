import Rtl.PinsCrc
import Rtl.PinsI2cRestart
import Rtl.PinsRead
import Rtl.PinsWs2812
open Rtl.Chip Corollary Corollary.Proofs Corollary.Programs

/-! For each pin theorem, write one run to `OUT` with inputs and expected outputs per clock.  The input pins include what the peer answers.  The last column is MISO, `x` in the clocks for which no theorem gives
its level: `read_sees` gives it where SCK rises in a read frame. -/

def hex2 (n : Nat) : String := let s := String.ofList (Nat.toDigits 16 n); if s.length < 2 then "0" ++ s else s

/-- The run of a session of the host, with the pins that `loopF` applies. -/
def dumpActs (name : String) (acts : List SpiAct) (env : Env) : IO Unit := do
  let some dir ← IO.getEnv "OUT" | throw (IO.userError "set OUT")
  let mut st : ChipState := {}
  let mut env := env
  let mut ins := ""
  let mut outs := ""
  let mut k := 0
  for x in acts do
    let mut word : Word := 0
    let mut rises := 0
    let mut sck := false
    for (h, op) in x.wave.zip x.ops do
      let o := st.outputs
      let r := env.pads k o
      let p := pinsWith h r.1
      let mut miso := "x"
      if let .read _ := x then
        if h.1 == 1 && !sck then
          miso := if (onMiso word)[rises]! then "1" else "0"
          rises := rises + 1
      ins := ins ++ hex2 p.ui_in.toNat ++ hex2 p.uio_in.toNat ++ "\n"
      outs := outs ++ hex2 o.uioOut.toNat ++ " " ++ hex2 o.uioOe.toNat ++ " " ++ hex2 o.uoOut.toNat ++ " " ++ miso ++ "\n"
      if let some (.read a) := op then word := (st.hostRead a).1
      sck := h.1 == 1
      st := (st.step r.1 op).1
      env := r.2
      k := k + 1
  IO.FS.writeFile (dir ++ "/" ++ name ++ ".in") ins
  IO.FS.writeFile (dir ++ "/" ++ name ++ ".lean") outs

/-- The run of `onPins ws n env`. -/
def dump (name : String) (ws : List (BitVec 7 × Word)) (n : Nat) (env : Env) : IO Unit :=
  dumpActs name (ws.map (fun w => .write w.1 w.2) ++ [.rest n]) env

def b0 : BitVec 8 := 0xA3
#eval dump "uart_tx" (uartTxW 1 b0) 120 UartTx.idleEnv
#eval dump "uart_tx_div3" (uartTxW 3 b0) 300 UartTx.idleEnv
#eval dumpActs "uart_rx" (readBack (uartRxW 1) (1 + 12 * 8) (Reg.rxf uartRxSm) 1) (.stimulus (uartFrame (onClock (loadW uartRxSm (uartRx 1)) 0 + 4) 8 b0))
#eval dump "uart_rx_div3" (uartRxW 3) (1 + 12 * 24) (.stimulus (uartFrame (onClock (loadW uartRxSm (uartRx 3)) 0 + 4) 24 b0))
#eval for (mode, cpol, cpha) in [(0, false, false), (1, false, true), (2, true, false), (3, true, true)] do
  dump s!"spi_mode{mode}" (spiW cpol cpha b0) 53 spiEnv
  dumpActs s!"spi_mode{mode}_div2" (readBack (bootW spiSm (spiMode cpol cpha 2 8) [b0.setWidth 32 <<< 24]) 97 (Reg.rxf spiSm) 1) spiEnv
#eval dump "jtag_tdi" (jtagW 1 0x0F b0) 53 (.loopback [(jtagTdi, jtagTdo)])
#eval dump "jtag_tms" (jtagW 1 b0 0x00) 53 (.loopback [(jtagTdi, jtagTdo)])
#eval dumpActs "jtag_div2" (readBack (jtagW 2 0x0F b0) 97 (Reg.rxf jtagSm) 1) (.loopback [(jtagTdi, jtagTdo)])
#eval dumpActs "ps2" (readBack (ps2W 1) 961 (Reg.rxf ps2Sm) 1) (.stimulus (ps2Frame (onClock (loadW ps2Sm (ps2Rx 1)) 0 + 4) ps2Half b0))
#eval dump "ps2_div2" (ps2W 2) 961 (.stimulus (ps2Frame (onClock (loadW ps2Sm (ps2Rx 2)) 0 + 4) ps2Half b0))
#eval dump "ws2812" (ws2812W 1 b0) 261 (constEnv (BitVec.allOnes 20))
#eval dump "ws2812_div3" (ws2812W 3 b0) 747 (constEnv (BitVec.allOnes 20))
#eval dump "can_quiet" (canW b0) canCycles canQuietEnv
#eval dumpActs "can_node" (readBack (canW b0) canCycles (Reg.rxf canTxSm) 1) canNodeEnv
#eval dumpActs "nec" (readBack (necW necDiv) (4 + (necFrameLen (necTestWord b0) + 4) * 14062) (Reg.rxf necSm) 1) (necEnv necDiv 14062 b0)
#eval dump "nec_div4" (necW 4) (4 + (necFrameLen (necTestWord b0) + 4) * necPeriod 4) (necEnv 4 (necPeriod 4) b0)
#eval dump "swd_write" (swdW 1 (swdWrite false 2 (swdDataOf b0))) 253 (swdEnv [])
#eval dump "swd_write_div2" (swdW 2 (swdWrite false 2 (swdDataOf b0))) 493 (swdEnv [])
#eval dumpActs "swd_read" (readBack (swdW 1 (swdRead false 0)) 253 (Reg.rxf swdSm) 3) (swdEnv [swdDataOf b0])
#eval dump "i2c_write" (i2cW (i2cWriteWords picoI2c b0)) 700 (picoI2c.env [])
#eval dumpActs "i2c_read" (readBack (i2cW (i2cReadWords picoI2c)) 700 (Reg.rxf i2cSm) 2) (picoI2c.env [b0])
#eval dumpActs "usb" (readBack (usbW b0) 1200 (Reg.rxf usbDecSm) 1) usbBus
#eval dump "i2c_fast_write" (i2cFastW (i2cWriteWords fastI2c b0)) 400 (fastI2c.env [])
#eval dumpActs "i2c_fast_read" (readBack (i2cFastW (i2cReadWords fastI2c)) 400 (Reg.rxf i2cSm) 2) (fastI2c.env [b0])
#eval dumpActs "i2c_sniff_write" (readBack (i2cSniffW (i2cWriteWords fastI2c b0)) 300 (Reg.rxf i2cSniffSm) 3) (fastI2c.env [])
#eval dump "i2c_sniff_read" (i2cSniffW (i2cReadWords fastI2c)) 300 (fastI2c.env [b0])
#eval dump "i2c_sniff_restart" (i2cSniffW ((i2cRestartWords b0).take 10)) 600 (fastI2c.env [])
#eval dumpActs "spi_target" (readBack (spiTargetW b0 (b0.rotateLeft 1)) 40 (Reg.rxf spiTargetSm) 1) (.loopback spiLinkWires)
#eval dumpActs "edges" (readBack edgesW (47 + 6 + 57) (Reg.rxf edgesSm) 4) (.stimulus (edgesPads (4 + 6) (4 + 57)))
#eval dumpActs "crc" (readBack (crcW checkString) 0 (Reg.smCrc crcSm) 1) (constEnv (BitVec.allOnes 20))
