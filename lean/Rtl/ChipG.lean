import Rtl.Boot
import Corollary.Proofs.Spi
import Corollary.Proofs.I2c
import Corollary.Proofs.Jtag
import Corollary.Proofs.Ps2
import Corollary.Proofs.Ws2812
import Corollary.Proofs.Can
import Corollary.Proofs.NecNominal
import Corollary.Proofs.Swd
set_option linter.all false

/-!
# Protocol proofs from reset

Here the protocol theorems of `Corollary.Proofs` become theorems about the Verilog. Each of them
starts with a reset. Then the host's register writes arrive, one per clock, as the SPI port would
present them, and every pad is high meanwhile. The theorems that start at the SPI pins themselves
are in `Rtl/Pins*.lean`.

SPI, JTAG, PS/2 and SWD run at divider 2 here, NEC at 4 and the UART receiver at 3, which aren't the
dividers of the images that `corollary emit` writes. The theorems in `Rtl/Pins*.lean` are about the
emitted images where they can hold.
-/

namespace Rtl.Chip
open Corollary Corollary.Proofs Corollary.Programs

/-- A clock in which the host writes a register, on a chip whose machines are off. The write
happens, the synchronizer moves on by one, and nothing else changes. -/
theorem step_write {st : ChipState} (h : atRest st = true) (a : BitVec 7) (v : Word) (s1 s2 p : BitVec 20) :
    ((withSync s1 s2 st).step p (some (.write a v))).1 = withSync p s1 (st.hostWrite a v) := by
  simp only [ChipState.step, steps_rest h, hostWrite_sync]; rfl

-- the kernel evaluates the loads, and the elaborator must not try to
attribute [local irreducible] runCollect runFeed ChipState.step ChipState.hostWrite
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-! ## The chip after a boot -/

/-- **A boot ends in the chip that the runs of `Corollary.Proofs` start from.** After the operations
`ops`, which leave every machine off, the host puts `words` into the TX FIFO of machine `sm`, one
per clock, and switches the machines of `mask` on. -/
theorem bootM_ready {ops : List (Option HostOp)} {st : ChipState} (h : bootM ops = st) (hr : atRest st = true)
    (h1 : st.sync1 = BitVec.allOnes 20) (h2 : st.sync2 = BitVec.allOnes 20) (sm : Fin 3) (words : List Word) (mask : Nat) :
    bootM (ops ++ words.map (fun w => some (.write (Reg.txf sm) w)) ++ [some (.write Reg.ctrl (BitVec.ofNat 32 mask))]) =
      ready st sm words mask := by
  have one : ∀ {st : ChipState}, atRest st = true → st.sync1 = BitVec.allOnes 20 → st.sync2 = BitVec.allOnes 20 → ∀ a v,
      (st.step (BitVec.allOnes 20) (some (.write a v))).1 = st.hostWrite a v := by
    intro st hr h1 h2 a v
    have e : withSync (BitVec.allOnes 20) (BitVec.allOnes 20) st = st :=
      (show _ = withSync st.sync1 st.sync2 st by rw [h1, h2]).trans rfl
    have := step_write hr a v (BitVec.allOnes 20) (BitVec.allOnes 20) (BitVec.allOnes 20)
    rwa [← hostWrite_sync, e] at this
  have key : ∀ (words : List Word) {st : ChipState}, atRest st = true → st.sync1 = BitVec.allOnes 20 → st.sync2 = BitVec.allOnes 20 →
      (words.map (fun w => some (HostOp.write (Reg.txf sm) w)) ++ [some (HostOp.write Reg.ctrl (BitVec.ofNat 32 mask))]).foldl
        (fun st op => (st.step (BitVec.allOnes 20) op).1) st = ready st sm words mask := by
    intro words
    induction words with
    | nil => intro st hr h1 h2; exact one hr h1 h2 _ _
    | cons w words ih =>
        intro st hr h1 h2
        have hs : (push st sm w).sync1 = st.sync1 ∧ (push st sm w).sync2 = st.sync2 := by rw [Lanes.push_eq]; split <;> exact ⟨rfl, rfl⟩
        rw [List.map_cons, List.cons_append, List.foldl_cons, one hr h1 h2]
        exact ih (push_rest hr sm w).1 (hs.1.trans h1) (hs.2.trans h2)
  subst h
  rw [bootM, List.append_assoc, List.foldl_append]
  exact key words hr h1 h2

/-- The host's writes for `fw`, one per clock, leave the chip that `Corollary.Proofs` calls
`loaded sm fw`, with every machine off. -/
def loads (sm : Nat) (fw : Firmware) : Bool :=
  decide (bootM ((loadOps sm fw).map some ++ [none]) = loaded sm fw) && atRest (loaded sm fw) &&
    decide ((loaded sm fw).sync1 = BitVec.allOnes 20) && decide ((loaded sm fw).sync2 = BitVec.allOnes 20)

/-- If the program `loads`, `boot` ends in the chip with the program loaded, the words in the FIFO
and the machine on. -/
theorem bootM_boot (sm : Fin 3) {fw : Firmware} (h : loads sm fw = true) (words : List Word) :
    bootM (boot sm fw words) = words.foldl (fun st w => push st sm w) (enable (loaded sm fw) (1 <<< (sm : Nat))) := by
  simp only [loads, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hm : ∀ sm : Fin 3, ((⟨1 <<< (sm : Nat), by revert sm; decide⟩ : Fin 16) : Nat) = 1 <<< (sm : Nat) := fun _ => rfl
  rw [boot, bootM_ready h1 h2 h3 h4 sm words, ← hm sm, ready_eq sm _ _ (atRest_iff.mp h2).1]

/-! ## The UART transmitter -/

/-- What the host does before a transmission: load the program and the settings, wait one clock, put
the byte into the TX FIFO, switch the machine on. -/
def uartBoot (d : Nat) (b : BitVec 8) : List (Option HostOp) :=
  (loadOps uartTxSm (uartTx d)).map some ++
    [none, some (.write (Reg.txf uartTxSm) (b.setWidth 32)), some (.write Reg.ctrl (BitVec.ofNat 32 (1 <<< uartTxSm)))]

/-- The writes of `uartBoot` lead to the state that the model's theorems on the UART transmitter
start from. -/
theorem uartBoot_eq {d : Nat} (h : loads uartTxSm (uartTx d) = true) (b : BitVec 8) : bootM (uartBoot d b) = uartTxStart d b := by
  rw [show uartBoot d b = boot uartTxSm (uartTx d) [b.setWidth 32] by simp [uartBoot, boot]]
  exact bootM_boot (0 : Fin 3) h _

/-- **The chip's Verilog sends every byte as a correct 8N1 frame** (eight data bits, no parity, one
stop bit).

After a reset and the register writes of `uartBoot`, one per clock, the TX pin carries 9 clocks of
idle, the start bit, the eight data bits and the stop bit at 8 clocks each, and 16 clocks of idle.
`x` and `y` stand for everything that the model doesn't mention, such as the SPI pins. -/
theorem rtl_uart_tx_div1 (b : BitVec 8) (x : Rest) (y : Nat → Rest) :
    pinTrace (runR (fun _ => none) y (8 * 1 + 1 + 80 * 1 + 16) 0 (bootR x (uartBoot 1 b)) (constEnv (BitVec.allOnes 20))).1 uartTxPin =
      uartTxExpected 1 b 16 := by
  have h := boot_holds x (uartBoot 1 b)
  rw [uartBoot_eq (by decide +kernel)] at h
  rw [rtl_collect _ _ h]; exact uart_tx_frame_div1 b

/-- **The chip's Verilog sends every byte as a correct 8N1 frame** at divider 3, with 24 clocks per
bit. -/
theorem rtl_uart_tx_div3 (b : BitVec 8) (x : Rest) (y : Nat → Rest) :
    pinTrace (runR (fun _ => none) y (8 * 3 + 1 + 80 * 3 + 16) 0 (bootR x (uartBoot 3 b)) (constEnv (BitVec.allOnes 20))).1 uartTxPin =
      uartTxExpected 3 b 16 := by
  have h := boot_holds x (uartBoot 3 b)
  rw [uartBoot_eq (by decide +kernel)] at h
  rw [rtl_collect _ _ h]; exact uart_tx_frame_div3 b

variable (x : Rest) (y : Nat → Rest)

/-! ## The protocols -/

/-- The host's writes lead to the state that the model's theorems on the UART receiver start from. -/
theorem b_uartRx : bootM (boot uartRxSm (uartRx 3) []) = uartRxStart 3 := bootM_boot (1 : Fin 3) (by decide +kernel) _
/-- The host's writes lead to the state that the model's theorems on SPI start from, in all four
modes. -/
theorem b_spi : ∀ (cpol cpha : Bool) (w : BitVec 8),
    bootM (boot spiSm (spiMode cpol cpha 2 8) [w.setWidth 32 <<< 24]) = spiModeStart cpol cpha 2 w := by
  have h : ∀ cpol cpha : Bool, loads spiSm (spiMode cpol cpha 2 8) = true := by decide +kernel
  exact fun cpol cpha w => bootM_boot (0 : Fin 3) (h cpol cpha) _
/-- SPI in all four modes: MOSI carries the byte at the sampling edges of SCK, and with MISO wired
to MOSI the byte is received. -/
theorem rtl_spi (cpol cpha : Bool) (w : BitVec 8) :
    let r := fromReset (boot spiSm (spiMode cpol cpha 2 8) [w.setWidth 32 <<< 24]) x y spiEnv (spiCycles 2)
    sampleAtEdges (sampleLevel cpol cpha) cpol (pinTrace r.1 spiSck) (pinTrace r.1 spiMosi) = msbBits w ∧
      rxOfR r.2.1 spiSm = [w.setWidth 32] := by
  have h := fromReset_eq _ _ (b_spi cpol cpha w) x y spiEnv (spiCycles 2)
  have t1 := spi_modes_mosi_bits cpol cpha w
  have t2 := spi_modes_loopback cpol cpha w
  unfold spiModeView spiModeRun at t1; unfold spiModeRun at t2
  dsimp only at t1 ⊢
  rw [h.1, h.2.1, t2]
  exact ⟨(Prod.mk.inj t1).1, rfl⟩

/-- The host's writes lead to the state that the model's theorems on JTAG start from. -/
theorem b_jtag : ∀ tdi : BitVec 8, bootM (boot jtagSm (jtag 2) [jtagWord 0x0F tdi]) = jtagStart 2 0x0F tdi :=
  fun _ => bootM_boot (0 : Fin 3) (by decide +kernel) _
/-- JTAG: TDI carries the byte at the rising edges of TCK, and with TDO wired to TDI the byte is
received. -/
theorem rtl_jtag (tdi : BitVec 8) :
    let r := fromReset (boot jtagSm (jtag 2) [jtagWord 0x0F tdi]) x y (.loopback [(jtagTdi, jtagTdo)]) (8 * 4 * 2 + 12 * 2 + 12)
    sampleAtRises (pinTrace r.1 jtagTck) (pinTrace r.1 jtagTdi) = msbBits tdi ∧ rxOfR r.2.1 jtagSm = [tdi.setWidth 32] := by
  have h := fromReset_eq _ _ (b_jtag tdi) x y (.loopback [(jtagTdi, jtagTdo)]) (8 * 4 * 2 + 12 * 2 + 12)
  have t1 := jtag_tdi_bits tdi
  have t2 := jtag_loopback tdi
  unfold jtagRun at t1 t2
  dsimp only
  rw [h.1, h.2.1, t1, t2]
  exact ⟨rfl, rfl⟩

/-- The host's writes lead to the state that the model's theorems on the PS/2 receiver start from. -/
theorem b_ps2 : bootM (boot ps2Sm (ps2Rx 2) []) = ps2Start 2 := bootM_boot (1 : Fin 3) (by decide +kernel) _
/-- The host's writes lead to the state that the model's theorems on WS2812 start from. -/
theorem b_ws2812 : ∀ g : BitVec 8, bootM (boot ws2812Sm (ws2812 1) [ws2812Word g 0 0]) = ws2812Start 1 g :=
  fun _ => bootM_boot (1 : Fin 3) (by decide +kernel) _
/-- WS2812: the pin carries the waveform of a 24-bit word, clock by clock. The green byte is `g`,
red and blue are 0. -/
theorem rtl_ws2812 (g : BitVec 8) :
    pinTrace (fromReset (boot ws2812Sm (ws2812 1) [ws2812Word g 0 0]) x y (constEnv (BitVec.allOnes 20)) (3 * 1 + 1 + 24 * 10 * 1 + 20)).1
      ws2812Pin = ws2812Expected 1 g 20 := by
  have t := ws2812_waveform_div1 g
  unfold ws2812Trace at t
  rw [(fromReset_eq _ _ (b_ws2812 g) x y _ _).1, t]

/-- The host's writes lead to the state that the model's theorems on the NEC receiver start from. -/
theorem b_nec : bootM (boot necSm (necRx 4) []) = enable (loaded necSm (necRx 4)) (1 <<< necSm) :=
  bootM_boot (0 : Fin 3) (by decide +kernel) _
/-- NEC infrared: a frame is decoded to the word with its four bytes. -/
theorem rtl_nec (c : BitVec 8) :
    rxOfR (fromReset (boot necSm (necRx 4) []) x y (.stimulus ((0, BitVec.allOnes 20) :: necFrame 7 (necPeriod 4) (necTestWord c)))
      (7 + (necFrameLen (necTestWord c) + 4) * necPeriod 4)).2.1 necSm = [necTestWord c] := by
  have t := nec_rx_decodes c
  unfold necRun at t; dsimp only at t
  rw [(fromReset_eq _ _ b_nec x y _ _).2.1, t]

/-- The host's writes lead to the state that the model's theorems on CAN start from. -/
theorem b_can : bootM (boot canTxSm (canTx canDiv) []) = canStart := bootM_boot (0 : Fin 3) (by decide +kernel) _
/-- CAN: the frame with its CRC and stuff bits is on the pin, clock by clock. -/
theorem rtl_can_tx (b : BitVec 8) :
    pinTrace (fedFromReset (boot canTxSm (canTx canDiv) []) x y canTxSm (canWords canId [b]) canQuietEnv canCycles).1 canTxPin = canExpected b := by
  have t := can_tx_frame b
  unfold canTrace canRun at t
  rw [(fedFromReset_eq _ _ b_can x y _ _ _ _).1, t]
/-- CAN with a second node on the bus: the node acknowledges the frame, and the transmitter reports
that. -/
theorem rtl_can_ack (b : BitVec 8) :
    let r := fedFromReset (boot canTxSm (canTx canDiv) []) x y canTxSm (canWords canId [b]) canNodeEnv canCycles
    (rxOfR r.2.1 canTxSm, ((nodeOf r.2.2).map (·.acks)).getD 0) = ([0], 1) := by
  have h := fedFromReset_eq _ _ b_can x y canTxSm (canWords canId [b]) canNodeEnv canCycles
  have t := can_ack_seen b
  unfold canAckRun canRun at t
  dsimp only
  rw [h.2.1, h.2.2.2]
  revert t
  generalize runFeed canStart canTxSm (canWords canId [b]) canNodeEnv canCycles = r
  obtain ⟨r1, r2, r3⟩ := r
  exact id

/-- The host's writes lead to the state that the model's theorems on I2C start from. -/
theorem b_i2c : bootM (boot i2cSm (i2c 1) []) = picoI2c.start 1 := bootM_boot (1 : Fin 3) (by decide +kernel) _
/-- I2C write: the target receives the address byte and the data byte, and at the end no NAK flag is
up. -/
theorem rtl_i2c_write (data : BitVec 8) :
    let r := fedFromReset (boot i2cSm (i2c 1) []) x y i2cSm (i2cWriteWords picoI2c data) (picoI2c.env []) (i2cCyclesAt 1)
    ((slaveOf r.2.2).map I2cSlave.received).getD [] = [0x84, data.toNat] ∧ r.2.1.top.ch_irq_0 = 0#8 := by
  have h := fedFromReset_eq _ _ b_i2c x y i2cSm (i2cWriteWords picoI2c data) (picoI2c.env []) (i2cCyclesAt 1)
  have t := i2c_write_delivers data
  unfold i2cWriteRunAt i2cRun at t
  dsimp only
  rw [h.2.2.1, h.2.2.2]
  revert t
  generalize runFeed (picoI2c.start 1) i2cSm (i2cWriteWords picoI2c data) (picoI2c.env []) (i2cCyclesAt 1) = r
  obtain ⟨r1, r2, r3⟩ := r
  intro t; dsimp only at t ⊢
  exact ⟨(Prod.mk.inj t).1, (Prod.mk.inj (Prod.mk.inj t).2).1⟩
/-- I2C read: the target's byte arrives in the FIFO, behind the address byte as it was read back
from the bus. -/
theorem rtl_i2c_read (v : BitVec 8) :
    let r := fedFromReset (boot i2cSm (i2c 1) []) x y i2cSm (i2cReadWords picoI2c) (picoI2c.env [v]) (i2cCyclesAt 1)
    rxOfR r.2.1 i2cSm = [0x85, v.setWidth 32] ∧ r.2.1.top.ch_irq_0 = 0#8 := by
  have h := fedFromReset_eq _ _ b_i2c x y i2cSm (i2cReadWords picoI2c) (picoI2c.env [v]) (i2cCyclesAt 1)
  have t := i2c_read_receives v
  unfold i2cReadRunAt i2cRun at t
  dsimp only
  rw [h.2.1, h.2.2.1]
  revert t
  generalize runFeed (picoI2c.start 1) i2cSm (i2cReadWords picoI2c) (picoI2c.env [v]) (i2cCyclesAt 1) = r
  obtain ⟨r1, r2, r3⟩ := r
  intro t; dsimp only at t ⊢
  exact ⟨(Prod.mk.inj t).1, (Prod.mk.inj (Prod.mk.inj t).2).1⟩

/-- `runPads` of the protocol proofs ends like `runM`. -/
theorem pads_eq : ∀ (n k : Nat) (st : ChipState) (env : Env) (acc : Array (ChipOut × BitVec 20)),
    (runPadsAux n k st env acc).2 = (runM (fun _ => none) n k st env).2
  | 0, _, _, _, _ => rfl
  | n + 1, k, st, env, acc => by unfold runPadsAux runM; dsimp only; exact pads_eq n (k + 1) _ _ _

/-- The host's writes lead to the state that the model's theorems on an SWD write start from. -/
theorem b_swdW : ∀ b : BitVec 8, bootM (boot swdSm (swd 2) (swdWrite false 2 (swdDataOf b))) = swdStart 2 (swdWrite false 2 (swdDataOf b)) :=
  fun _ => bootM_boot (0 : Fin 3) (by decide +kernel) _
/-- SWD write: the target receives the request and the data word, both with good parity, and the
host gets the acknowledge OK. -/
theorem rtl_swd_write (b : BitVec 8) :
    let r := fromReset (boot swdSm (swd 2) (swdWrite false 2 (swdDataOf b))) x y (swdEnv []) (swdCycles 2)
    ((targetOf r.2.2).map (·.requests)).getD [] = [((swdRequestByte false false 2).toNat, true)] ∧
      ((targetOf r.2.2).map (·.written)).getD [] = [((swdDataOf b).toNat, true)] ∧ rxOfR r.2.1 swdSm = [swdAckOk] := by
  have h := fromReset_eq _ _ (b_swdW b) x y (swdEnv []) (swdCycles 2)
  have t := swd_write_delivers b
  have e : (swdWriteRun 2 b).2 = (runCollect (swdStart 2 (swdWrite false 2 (swdDataOf b))) (swdEnv []) (swdCycles 2)).2 := by
    unfold swdWriteRun runPads runCollect; rw [pads_eq, collect_eq]
  unfold swdWriteResult at t
  dsimp only
  rw [h.2.1, h.2.2.2, ← e]
  revert t
  generalize swdWriteRun 2 b = r
  obtain ⟨r1, r2, r3⟩ := r
  dsimp only
  cases targetOf r3 with
  | none => intro t; exact absurd (Prod.mk.inj t).1 (by simp)
  | some m =>
      intro t; dsimp only at t
      exact ⟨(Prod.mk.inj t).1, (Prod.mk.inj (Prod.mk.inj t).2).1, (Prod.mk.inj (Prod.mk.inj t).2).2⟩

end Rtl.Chip
