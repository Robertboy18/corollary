import Rtl.ChipH

/-!
# Low-speed USB pins

These are theorems about the Verilog with the three USB images that `corollary emit` writes,
`usb_tx`, `usb_edge` and `usb_nrzi`, all loaded at once. Each of them is assembled from address 0,
and `Firmware.at` moves it to its place in the program memory, as the host driver does. After a
reset the host loads the three programs over the SPI port, starts the transmitter at its entry point
(`jmp 4` through SMn_INSTR), queues the four words of one packet, switches the three machines on in
one write and leaves the port alone. The packet is DATA0 with the payload `b`, `0x5A`.

The bus is D+ (`uio[5]`) and D- (`uio[6]`), looped back to the receiver's pins (`ui_in[3]`,
`ui_in[4]`). With both drivers off, D+ is low and D- is high. What we look at is the level and the
output enable of both lines on every clock from reset to the end of the run (`usbLines`), and what
the receiver's programs have put into the RX FIFO inside the chip at the end (not a host read).

The host computes the queued words with `usbDataTxWords`, from the symbols that `usbTxWave` also
uses. So `pins_usb_tx` says that the lines carry the symbols that the host has encoded. That these
symbols are the packet, up to its CRC16, is `pins_usb_loopback`, whose right side doesn't use the
encoder.
-/

namespace Rtl.Chip
open Corollary Corollary.Proofs Corollary.Programs

-- the kernel evaluates the runs, and the elaborator must not try to
attribute [local irreducible] runCollect ChipState.step ChipState.hostWrite
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- one evaluation at a time, so that their memory does not add up
set_option Elab.async false

/-- The writes that load the three USB programs and start the transmitter at its entry point. -/
def usbLoadW : List (BitVec 7 × Word) :=
  loadW usbTxSm usbTxAt ++ loadW usbEdgeSm usbEdgeAt ++ loadW usbDecSm usbDecAt ++ [(Reg.smInstr usbTxSm, Reg.instrWord (.jmp .always 4))]

/-- The writes of a host that sends one USB packet, with `b` as its first data byte. -/
def usbW (b : BitVec 8) : List (BitVec 7 × Word) := sessionW usbLoadW usbTxSm (usbDataTxWords usbPidData0 (usbPayload b)) 7 []

/-- The word with the first four bytes of the packet, the first bit lowest: SYNC, PID, `b`, `0x5A`. -/
def usbWord (b : BitVec 8) : Word := (0x5A : BitVec 8) ++ (b ++ (usbPidByte usbPidData0 ++ usbSync))

/-- The pads of the looped back bus while nobody drives the two lines. -/
def usbPads : BitVec 20 := (usbBus.pads 0 usbLoaded.outputs).1

/-- The 1,203 clocks after the boot, for every payload byte `b`. The chip drives D+ and D- as
`usbTxWave` says for the packet, the decoder has the word with the payload in its RX FIFO, and the
IRQ flags 0, 2 and 3 are set. -/
theorem usb_received (b : BitVec 8) : (runCollect (usbReady usbPads b) usbBus 1203).1.map usbLines = (usbTxWave (usbSyms b) 1203).map usbDrives ∧
    ((runCollect (usbReady usbPads b) usbBus 1203).2.1.sm usbDecSm).rx.data = [usbWord b] ∧
      (runCollect (usbReady usbPads b) usbBus 1203).2.1.shared.irq = 0x0D := by
  have h := usb_all (s := usbPads) (n := 1203) (Q := fun b st => (st.sm usbDecSm).rx.data == [usbWord b] && st.shared.irq == 0x0D)
    (fun x y z => match x, y, z with
    | false, false, false => by decide +kernel
    | false, false, true => by decide +kernel
    | false, true, false => by decide +kernel
    | false, true, true => by decide +kernel
    | true, false, false => by decide +kernel
    | true, false, true => by decide +kernel
    | true, true, false => by decide +kernel
    | true, true, true => by decide +kernel) b
  exact ⟨h.1, eq_of_beq (Bool.and_eq_true_iff.mp h.2).1, eq_of_beq (Bool.and_eq_true_iff.mp h.2).2⟩

/-- The writes lead to the chip with the three programs loaded. -/
theorem usb_boots : Boots usbLoadW usbLoaded := ⟨by decide +kernel, by decide +kernel⟩

/-- The session is `usb_received` after a boot that drives neither of the two lines. -/
theorem usb_session (b : BitVec 8) :
    let run := onPins (usbW b) 1200 usbBus
    run.1.map usbLines = List.replicate 18905 (none, none) ++ (runCollect (usbReady usbPads b) usbBus 1203).1.map usbLines ∧
      rxOfR run.2.1.chip usbDecSm = ((runCollect (usbReady usbPads b) usbBus 1203).2.1.sm usbDecSm).rx.data ∧
      run.2.1.chip.top.ch_irq_0 = (runCollect (usbReady usbPads b) usbBus 1203).2.1.shared.irq := by
  have hw : (usbDataTxWords usbPidData0 (usbPayload b)).length = 4 := by
    have : ∀ b : BitVec 8, (usbTxWords usbPidData0 [b, 0x5A]).length = 4 := by decide +kernel
    rw [← this b, usbTxWords, ← usbDataSymbols_eq]; rfl
  have ho : Lanes.squash (Lanes.mapRuns usbLines (bootRuns usbLoadW ++ [(326 * 4 + 323, usbLoaded.outputs)])) =
      Lanes.squash [(18905, (none, none))] := by decide +kernel
  have h := onPins_collect (usb_boots.sync usbPads usbPads) (sm := usbTxSm) (by decide) (usbDataTxWords usbPidData0 (usbPayload b)) 7 1200
    (env := usbBus) (env' := usbBus) (p := usbPads) (beside_loopback (fun _ _ => rfl) _ _ _) rfl rfl (settles_sync _ _ _ _ _ _)
  rw [show ready (withSync usbPads usbPads usbLoaded) usbTxSm (usbDataTxWords usbPidData0 (usbPayload b)) 7 = usbReady usbPads b from
    ready_sync _ _ _ _ _ _] at h
  intro run
  have hr : run = onPins (sessionW usbLoadW usbTxSm (usbDataTxWords usbPidData0 (usbPayload b)) 7 []) 1200 usbBus := rfl
  rw [hr]
  refine ⟨?_, h.2.1 usbDecSm, h.2.2.1⟩
  rw [h.1, List.map_append, hw]
  congr 1
  rw [show (withSync usbPads usbPads usbLoaded).outputs = usbLoaded.outputs from rfl, outsBefore_map _ ho]
  simp only [Lanes.expand_cons, Lanes.expand_nil, List.append_nil]

/-- **One packet at the pins, with the emitted images.** For every first payload byte `b`, D+ and D-
are both let go for 18,905 clocks from reset, and then carry `usbTxWave` clock for clock, both
driven or both let go. That's one clock let go, 20 clocks of J, each symbol of the packet (SYNC,
PID, payload, CRC16, with bit stuffing and NRZI) for 16 clocks, the end of packet, and let go again. -/
theorem pins_usb_tx (b : BitVec 8) : (onPins (usbW b) 1200 usbBus).1.map usbLines =
    List.replicate 18905 (none, none) ++ (usbTxWave (usbSyms b) 1203).map usbDrives := by
  rw [(usb_session b).1, (usb_received b).1]

/-- **One packet, received at the pins.** For every `b` the RX FIFO of the decoder holds one word,
the first 32 bits of the packet of `pins_usb_tx` without stuffing: SYNC, PID, `b` and `0x5A`. The
interrupt flags at the end are the end of packet from the transmitter and the start and the end of
packet from the receiver. The theorem says nothing about the received CRC16, which the program
leaves in its shift register. For the model, `usb_loopback` has it, in what a host collects from
there. -/
theorem pins_usb_loopback (b : BitVec 8) :
    let run := onPins (usbW b) 1200 usbBus
    rxOfR run.2.1.chip usbDecSm = [usbWord b] ∧ run.2.1.chip.top.ch_irq_0 = 0x0D :=
  ⟨(usb_session b).2.1.trans (usb_received b).2.1, (usb_session b).2.2.trans (usb_received b).2.2⟩

end Rtl.Chip
