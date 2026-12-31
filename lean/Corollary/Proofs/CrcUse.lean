import Corollary.Proofs.I2c
import Corollary.Proofs.Uart
import Corollary.Programs.Usb

/-!
# Checking CRCs within protocols

The nice thing about having the CRC in the shift register is that an existing program gets a
checksum without a single new instruction. Here are two that do: our I2C program and our UART
receiver, unchanged, with only the CRC unit switched on in their settings (`crcIn` and the
polynomial). Both programs shift in every data bit with `in pins, 1`, so the unit sees exactly the
data bits.

* `i2c_pec_write`, `i2c_pec_read`: the I2C program reads SDA for every data bit and checks the
  acknowledge with `jmp pin`. So with CRC-8 (polynomial 0x07, most significant bit first) the
  register holds the SMBus packet error code of every byte on the bus, the address included, written
  or read.
* `uart_rx_modbus`: with CRC-16/MODBUS (reflected polynomial 0xA001, the host writes the start value
  0xFFFF) the UART receiver's register holds the Modbus RTU CRC of the bytes that it received.

The CRCs they are compared with are written out below bit by bit, from the definitions of the two
protocols. `Corollary.Proofs.Crc` checks the same settings against the published check values.
-/

namespace Corollary.Proofs

open Programs

-- the kernel evaluates the runs, and the elaborator must not try to
attribute [local irreducible] runFeed runCollect ChipState.step ChipState.hostWrite
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The packet error code of SMBus: CRC-8 with polynomial 0x07, start value 0, most significant bit
first. -/
def smbusPec (bytes : List (BitVec 8)) : BitVec 8 :=
  bytes.foldl (fun crc b => (List.range 8).foldl (fun c i =>
    let fb := c.getLsbD 7 != b.getLsbD (7 - i)
    if fb then (c <<< 1) ^^^ 0x07 else c <<< 1) crc) 0

/-- The CRC of Modbus RTU: CRC-16 with the reflected polynomial 0xA001, start value 0xFFFF, no
inversion at the end, least significant bit first. -/
def modbusCrc (bytes : List (BitVec 8)) : BitVec 16 := (bytesBitsLsb bytes).foldl crc16Step 0xFFFF

/-- The I2C program with the CRC unit switched on for the packet error code. -/
def i2cPec (d : Nat) : Firmware :=
  let f := i2c d
  { f with config := { f.config with
      shift := { f.config.shift with crcIn := true, crcRight := false }, crcPoly := 0x07 <<< 24 } }

/-- The I2C controller of the pico-examples with these settings. -/
def pecI2c : I2cMaster := { picoI2c with fw := i2cPec }

/-- The packet error code is the top byte of the register. -/
def pecOf (crc : Word) : BitVec 8 := (crc >>> 24).setWidth 8

/-- Write one byte: what the target received, and the packet error code in the register. -/
def i2cPecWrite (data : BitVec 8) : List Nat × BitVec 8 :=
  let r := i2cRun pecI2c 1 (i2cWriteWords pecI2c data) [] (i2cCyclesAt 1)
  (r.received, pecOf r.crc)

/-- Read one byte: the RX FIFO, and the packet error code in the register. -/
def i2cPecRead (v : BitVec 8) : List Word × BitVec 8 :=
  let r := i2cRun pecI2c 1 (i2cReadWords pecI2c) [v] (i2cCyclesAt 1)
  (r.rx, pecOf r.crc)

/-- The target gets the address and the byte, and the register holds the packet error code of the
two. -/
theorem i2c_pec_write : ∀ data : BitVec 8, i2cPecWrite data = ([0x84, data.toNat], smbusPec [0x84, data]) :=
  fun data => eq_of_beq (i2cRun_of_check (L := (i2cWriteWords pecI2c 0).length) (by decide) (by decide +kernel)
    (ws := i2cWriteWords pecI2c) (rs := []) (N := i2cCyclesAt 1)
    (fun data r => (r.received, pecOf r.crc) == ([0x84, data.toNat], smbusPec [0x84, data])) (by decide +kernel) data)

/-- The controller gets the byte, and the register holds the packet error code of the address and
the byte. -/
theorem i2c_pec_read : ∀ v : BitVec 8, i2cPecRead v = ([0x85, v.setWidth 32], smbusPec [0x85, v]) :=
  fun v => eq_of_beq (i2cRun_of_check (L := (i2cReadWords pecI2c).length) (by decide) (by decide +kernel)
    (ws := fun _ => i2cReadWords pecI2c) (rs := [fun v => v]) (N := i2cCyclesAt 1)
    (fun v r => (r.rx, pecOf r.crc) == ([0x85, v.setWidth 32], smbusPec [0x85, v])) (by decide +kernel) v)

/-- The UART receiver with the CRC unit switched on for the Modbus CRC. -/
def uartRxModbus (d : Nat) : Firmware :=
  let f := uartRx d
  { f with config := { f.config with
      shift := { f.config.shift with crcIn := true, crcRight := true }, crcPoly := 0xA001 } }

/-- Receive two frames, `b` and then 0x5A, at 24 cycles per bit (divider 3) with 0xFFFF as the start
value: the RX FIFO and the CRC register. -/
def uartModbusRun (b : BitVec 8) : List Word × Word :=
  let st := (enable (loaded uartRxSm (uartRxModbus 3)) (1 <<< uartRxSm)).hostWrite (Reg.smCrc uartRxSm) 0xFFFF
  let env : Env := .stimulus (uartFrame 4 24 b ++ uartFrame (4 + 11 * 24) 24 0x5A)
  let st := (runCollect st env (4 + 23 * 24)).2.1
  ((st.sm uartRxSm).rx.data, (st.sm uartRxSm).crc)

/-- The receiver gets both bytes, `b` and 0x5A, and the register holds the Modbus CRC of the two. -/
theorem uart_rx_modbus : ∀ b : BitVec 8,
    uartModbusRun b = ([rxWord b, rxWord 0x5A], (modbusCrc [b, 0x5A]).setWidth 32) := by
  intro b
  obtain ⟨_, -, h⟩ := Lanes.collect_all (w := 8) (N := fun _ => 4 + 23 * 24)
    (F := (enable (loaded uartRxSm (uartRxModbus 3)) (1 <<< uartRxSm)).hostWrite (Reg.smCrc uartRxSm) 0xFFFF)
    (ws := []) (p := .stim) (sched := fun b => uartFrame 4 24 b ++ uartFrame (4 + 11 * 24) 24 0x5A)
    (segs := Lanes.segments (2 ^ 8) (fun _ => 4 + 23 * 24) fun a =>
      uartFrame 4 24 (BitVec.ofNat 8 a) ++ uartFrame (4 + 11 * 24) 24 0x5A)
    (P := fun b _ st _ => ((st.sm uartRxSm).rx.data, (st.sm uartRxSm).crc) ==
      ([rxWord b, rxWord 0x5A], (modbusCrc [b, 0x5A]).setWidth 32))
    (env := fun b => .stimulus (uartFrame 4 24 b ++ uartFrame (4 + 11 * 24) 24 0x5A))
    (by decide +kernel) (by decide +kernel) (fun _ => List.foldl_nil) (fun b => by simp [Lanes.Peer.at]) b
  exact eq_of_beq h

end Corollary.Proofs
