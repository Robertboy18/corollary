import Rtl.ChipG
import Corollary.Proofs.Usb
import Corollary.Proofs.Drives
set_option linter.all false

/-!
# UART RX, PS/2 RX and USB TX from reset

More theorems like those in `Rtl.ChipG`. After a reset and the host's register writes, the UART
receiver and the PS/2 receiver put what arrives on their pins into the RX FIFO, and the USB
transmitter sends its packet on D+ and D-. USB takes three programs at once, one on each machine.
Their run is evaluated here with the levels in the input synchronizer as a parameter (`usb_run`), so
that `Rtl/PinsUsb.lean` can use it too, for the session that starts at the SPI pins.
-/

namespace Rtl.Chip
open Corollary Corollary.Proofs Corollary.Programs
variable (x : Rest) (y : Nat → Rest)

/-- `uartRxResult` of the protocol proofs is what the receiver has in its RX FIFO after this run. -/
theorem uartRx_def (d p : Nat) (b : BitVec 8) : uartRxResult d p b =
    ((runCollect (uartRxStart d) (.stimulus (uartFrame 4 p b)) (4 + 12 * p)).2.1.sm uartRxSm).rx.data := rfl
/-- UART receiver: an 8N1 frame on RX leaves its byte in the FIFO. -/
theorem rtl_uart_rx (b : BitVec 8) :
    rxOfR (fromReset (boot uartRxSm (uartRx 3) []) x y (.stimulus (uartFrame 4 24 b)) (4 + 12 * 24)).2.1 uartRxSm = [rxWord b] :=
  ((fromReset_eq _ _ b_uartRx x y _ _).2.1 uartRxSm).trans ((uartRx_def 3 24 b).symm.trans (uart_rx_decodes_nominal b))

/-- `ps2Result` of the protocol proofs is what the receiver has in its RX FIFO after this run. -/
theorem ps2_def : ps2Result = fun d b =>
    ((runCollect (ps2Start d) (.stimulus (ps2Frame 4 ps2Half b)) (4 + 24 * ps2Half)).2.1.sm ps2Sm).rx.data := rfl
/-- PS/2: a frame from the device leaves its byte, the parity bit and the stop bit in the FIFO. -/
theorem rtl_ps2 (b : BitVec 8) :
    rxOfR (fromReset (boot ps2Sm (ps2Rx 2) []) x y (.stimulus (ps2Frame 4 ps2Half b)) (4 + 24 * ps2Half)).2.1 ps2Sm = [ps2Expected b] :=
  ((fromReset_eq _ _ b_ps2 x y _ _).2.1 ps2Sm).trans ((congrFun (congrFun ps2_def 2) b).symm.trans (ps2_rx_frame b))

/-! ## The USB low speed programs -/

-- the kernel evaluates the runs, and the elaborator must not try to
attribute [local irreducible] runCollect ChipState.step ChipState.hostWrite
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- one evaluation at a time, so that their memory does not add up
set_option Elab.async false

/-- The levels that the chip drives on D+ and D-, `none` for a line whose output enable is off. -/
def usbLines (o : ChipOut) : Option Bool × Option Bool := (pinDrive usbTxDp o, pinDrive usbTxDm o)

/-- What the two lines should show for a symbol: both are driven at its levels, or both are let go
if there's none. -/
def usbDrives : Option UsbSym → Option Bool × Option Bool
  | none => (none, none)
  | some s => (some s.dp, some s.dm)

/-- `usbLines` as a number, so that the kernel has little to evaluate: 0 if both lines are let go,
one more than D+ at bit 5 and D- at bit 6 if both are driven, and 1000 if only one is. -/
def usbWires (o : ChipOut) : Nat :=
  match Nat.beq (Nat.land o.uioOe.toNat 96) 96 with
  | true => Nat.succ (Nat.land o.uioOut.toNat 96)
  | false => match Nat.beq (Nat.land o.uioOe.toNat 96) 0 with
    | true => 0
    | false => 1000

/-- Unless it's 1000, the number says the same as `usbLines`. -/
theorem usbDrives_wires {o : ChipOut} (h : usbWires o ≠ 1000) : usbDrives (usbDriven (usbWires o)) = usbLines o := by
  have h1 : ∀ v : BitVec 8, Nat.beq (Nat.land v.toNat 96) 96 = (v.getLsbD usbTxDp && v.getLsbD usbTxDm) ∧
      Nat.beq (Nat.land v.toNat 96) 0 = (!v.getLsbD usbTxDp && !v.getLsbD usbTxDm) := by decide +kernel
  have h2 : ∀ v : BitVec 8, (Nat.land v.toNat 96).testBit 5 = v.getLsbD usbTxDp ∧ (Nat.land v.toNat 96).testBit 6 = v.getLsbD usbTxDm := by
    decide +kernel
  have e : usbLines o = (if o.uioOe.getLsbD usbTxDp then some (o.uioOut.getLsbD usbTxDp) else none,
      if o.uioOe.getLsbD usbTxDm then some (o.uioOut.getLsbD usbTxDm) else none) := rfl
  rw [usbWires, (h1 _).1, (h1 _).2] at h ⊢
  rw [e, ← (h2 o.uioOut).1, ← (h2 o.uioOut).2]
  revert h
  cases o.uioOe.getLsbD usbTxDp <;> cases o.uioOe.getLsbD usbTxDm <;> intro h
  · rfl
  · exact absurd rfl h
  · exact absurd rfl h
  · rfl

/-- The numbers of a run of `n` clocks with one packet in it, each with how many clocks it stays.
`l` is the level of D+ in every bit of the packet. -/
def usbTxWires (l : List Bool) (n : Nat) : List (Nat × Nat) := (1, 0) :: (20, 65) :: usbBitRuns (n - (69 + 16 * l.length)) l

/-- If the outputs have the numbers of a packet, the lines are driven as `usbTxWave` says. -/
theorem usbLines_eq {os : List ChipOut} {l : List Bool} {n : Nat} (h : os.map usbWires = Lanes.expand (usbTxWires l n)) :
    os.map usbLines = (usbTxWave (l.map usbData) n).map usbDrives := by
  have h1 : ∀ (k : Nat) (l : List Bool), ∀ x ∈ usbBitRuns k l, x.2 ≠ 1000 := by
    intro k l
    induction l with
    | nil => intro x hx; simp only [usbBitRuns, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> simp
    | cons b l ih => cases b <;> exact List.forall_mem_cons.mpr ⟨by decide, ih⟩
  have h2 : ∀ x ∈ Lanes.expand (usbTxWires l n), x ≠ 1000 := by
    intro x hx
    obtain ⟨y, hy, hx⟩ := List.mem_flatMap.mp hx
    rw [(List.mem_replicate.mp hx).2]
    exact (List.forall_mem_cons.mpr ⟨by decide, List.forall_mem_cons.mpr ⟨by decide, h1 _ l⟩⟩) y hy
  rw [usbTxWave_eq, usbTxRuns_eq, ← Lanes.map_expand, List.map_map, show ((1, 0) :: (20, 65) :: usbBitRuns (n - (69 + 16 * l.length)) l) =
    usbTxWires l n from rfl, ← h, List.map_map]
  exact List.map_congr_left fun o ho => (usbDrives_wires (h2 _ (h ▸ List.mem_map_of_mem ho))).symm

/-- The chip with the three programs loaded and the transmitter at its entry point, apart from what
is in the synchronizer. -/
def usbLoaded : ChipState :=
  (((applyWrites {} (loadOps usbTxSm usbTxAt ++ loadOps usbEdgeSm usbEdgeAt ++ loadOps usbDecSm usbDecAt)).hostWrite (Reg.smInstr usbTxSm)
    (Reg.instrWord (.jmp .always 4))).step (BitVec.allOnes 20) none).1

/-- The chip with the three programs loaded and switched on, the levels `s` in the synchronizer, and
one packet in the TX FIFO of the transmitter. -/
def usbReady (s : BitVec 20) (b : BitVec 8) : ChipState :=
  withSync s s (ready usbLoaded usbTxSm (usbDataTxWords usbPidData0 (usbPayload b)) 7)

/-- A table of words with a row for each `b`, read column by column, gives the rows back. -/
theorem columns_map {w : Nat} {ws : BitVec w → List Word} {L : Nat} (h : ∀ b, (ws b).length = L) (b : BitVec w) :
    ((List.range L).map fun i b => (ws b).getD i 0).map (· b) = ws b := by
  rw [← h b, List.map_map]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, h2]

/-- One run of `n` clocks for every payload byte `p b` at once. It checks that the lines show the
packet and that `Q b` holds for the chip at the end. -/
def usbCheck {w : Nat} (s : BitVec 20) (p : BitVec w → BitVec 8) (n : Nat) (Q : BitVec w → ChipState → Bool) : Bool :=
  Lanes.check (2 ^ w) (withSync s s (enable usbLoaded (7 : Fin 16))) (fun _ => []) (fun _ => n) (Lanes.still w n)
    [Lanes.start w (withSync s s (enable usbLoaded (7 : Fin 16)))
      (((List.range 4).map fun i b => (usbTxWords usbPidData0 [p b, 0x5A]).getD i 0).map fun f => ((0 : Fin 3), f))
      (.pulled [(usbTxDp, usbRxDp), (usbTxDm, usbRxDm)] [usbTxDp]) .idle] (List.range (2 ^ w))
    (fun a r x => (fun b r st _ => usbSame (Lanes.squash (Lanes.mapRuns (fun x => usbWires x.1) r))
        (Lanes.squash (usbTxWires (usbLevels usbPidData0 [p b, 0x5A]) n)) && Q b st) (BitVec.ofNat w a) r x.st x.env)

/-- If `usbCheck` passes, then for every `b` the lines show the packet with the payload byte `p b`,
and `Q b` holds for the chip at the end. -/
theorem usb_run {w : Nat} {s : BitVec 20} {p : BitVec w → BitVec 8} {n : Nat} {Q : BitVec w → ChipState → Bool}
    (hw : ∀ b, (usbTxWords usbPidData0 [p b, 0x5A]).length = 4) (h : usbCheck s p n Q = true) (b : BitVec w) :
    (runCollect (usbReady s (p b)) usbBus n).1.map usbLines = (usbTxWave (usbSyms (p b)) n).map usbDrives ∧
      Q b (runCollect (usbReady s (p b)) usbBus n).2.1 = true := by
  have hsz : usbLoaded.sms.size = numSM := by decide +kernel
  have hs : usbTxWords usbPidData0 [p b, 0x5A] = usbDataTxWords usbPidData0 (usbPayload (p b)) := by
    rw [usbTxWords, ← usbDataSymbols_eq]; rfl
  have hst : ∀ b, (((List.range 4).map fun i b => (usbTxWords usbPidData0 [p b, 0x5A]).getD i 0).map fun f => ((0 : Fin 3), f)).foldl
      (fun st x => push st x.1 (x.2 b)) (withSync s s (enable usbLoaded (7 : Fin 16))) =
        withSync s s (ready usbLoaded (0 : Fin 3) (usbTxWords usbPidData0 [p b, 0x5A]) (7 : Fin 16)) := fun b => by
    rw [← ready_sync, ready_eq (0 : Fin 3) (7 : Fin 16) _ (show (withSync s s usbLoaded).sms.size = numSM from hsz),
      show enable (withSync s s usbLoaded) (7 : Fin 16) = withSync s s (enable usbLoaded (7 : Fin 16)) from hostWrite_sync _ _ _ _ _,
      List.foldl_map]
    conv => rhs; rw [← columns_map hw b, List.foldl_map]
  obtain ⟨r, h1, h2⟩ := Lanes.collect_all (N := fun _ => n) (sched := fun _ => []) (env := fun _ => usbBus)
    (p := .pulled [(usbTxDp, usbRxDp), (usbTxDm, usbRxDm)] [usbTxDp]) (segs := Lanes.still w n)
    (P := fun b r st _ => usbSame (Lanes.squash (Lanes.mapRuns (fun x : ChipOut × BitVec 20 => usbWires x.1) r))
      (Lanes.squash (usbTxWires (usbLevels usbPidData0 [p b, 0x5A]) n)) && Q b st)
    (show (withSync s s (enable usbLoaded (7 : Fin 16))).sms.size = numSM by
      show (enable usbLoaded (7 : Fin 16)).sms.size = numSM
      rw [Lanes.enable_eq hsz]; exact hsz) h hst (fun _ => rfl) b
  rw [Bool.and_eq_true] at h2
  have e : withSync s s (ready usbLoaded (0 : Fin 3) (usbTxWords usbPidData0 [p b, 0x5A]) (7 : Fin 16)) = usbReady s (p b) := by
    rw [hs]; rfl
  rw [e] at h1 h2
  refine ⟨?_, h2.2⟩
  have hw : (runCollect (usbReady s (p b)) usbBus n).1.map usbWires = Lanes.expand (usbTxWires (usbLevels usbPidData0 [p b, 0x5A]) n) := by
    rw [h1, List.map_map, ← Lanes.expand_congr (usbSame_eq h2.1), ← Lanes.map_expand]; rfl
  rw [usbLines_eq hw, ← usbDataSymbols_eq]
  rfl

/-- `usb_run` for every payload byte, from eight evaluations, one for each value of its three
highest bits. That way the kernel needs less memory. -/
theorem usb_all {s : BitVec 20} {n : Nat} {Q : BitVec 8 → ChipState → Bool}
    (h : ∀ x y z : Bool, usbCheck s (fun b : BitVec 5 => .cons x (.cons y (.cons z b))) n (fun b st => Q (.cons x (.cons y (.cons z b))) st) = true)
    (b : BitVec 8) :
    (runCollect (usbReady s b) usbBus n).1.map usbLines = (usbTxWave (usbSyms b) n).map usbDrives ∧
      Q b (runCollect (usbReady s b) usbBus n).2.1 = true := by
  have hw : ∀ b : BitVec 8, (usbTxWords usbPidData0 [b, 0x5A]).length = 4 := by decide +kernel
  revert b
  exact BitVec.forall_cons_iff.mpr fun x => BitVec.forall_cons_iff.mpr fun y => BitVec.forall_cons_iff.mpr fun z b =>
    usb_run (p := fun b : BitVec 5 => .cons x (.cons y (.cons z b))) (fun _ => hw _) (h x y z) b

/-- What the host does before a USB packet: load the three programs, start the transmitter at its
entry point, give it the packet and switch the three machines on. One register write per clock. -/
def usbBoot (b : BitVec 8) : List (Option HostOp) :=
  (loadOps usbTxSm usbTxAt ++ loadOps usbEdgeSm usbEdgeAt ++ loadOps usbDecSm usbDecAt).map some ++
    [none, some (.write (Reg.smInstr usbTxSm) (Reg.instrWord (.jmp .always 4))), none] ++
    (usbDataTxWords usbPidData0 (usbPayload b)).map (fun w => some (.write (Reg.txf usbTxSm) w)) ++
    [some (.write Reg.ctrl (BitVec.ofNat 32 ((1 <<< usbTxSm) ||| (1 <<< usbEdgeSm) ||| (1 <<< usbDecSm))))]

/-- The writes of `usbBoot` lead to `usbReady`, with all pads high. -/
theorem usbBoot_eq (b : BitVec 8) : bootM (usbBoot b) = usbReady (BitVec.allOnes 20) b := by
  have h : bootM ((loadOps usbTxSm usbTxAt ++ loadOps usbEdgeSm usbEdgeAt ++ loadOps usbDecSm usbDecAt).map some ++
      [none, some (.write (Reg.smInstr usbTxSm) (Reg.instrWord (.jmp .always 4))), none]) =
        withSync (BitVec.allOnes 20) (BitVec.allOnes 20) usbLoaded := by decide +kernel
  exact (bootM_ready h (by decide +kernel) rfl rfl (0 : Fin 3) _ _).trans (ready_sync _ _ _ _ _ _)

/-- `usb_tx_bus` of the protocol proofs starts from a state that takes several host writes in one
clock. This is the same statement for an order of writes that the SPI port can produce, and it also
says that the two lines are driven together and let go together. -/
theorem usb_tx_boot (b : BitVec 8) :
    (runCollect (bootM (usbBoot b)) usbBus 1200).1.map usbLines = (usbTxWave (usbSyms b) 1200).map usbDrives := by
  rw [usbBoot_eq]
  exact (usb_all (Q := fun _ _ => true) (fun x y z => match x, y, z with
    | false, false, false => by decide +kernel
    | false, false, true => by decide +kernel
    | false, true, false => by decide +kernel
    | false, true, true => by decide +kernel
    | true, false, false => by decide +kernel
    | true, false, true => by decide +kernel
    | true, true, false => by decide +kernel
    | true, true, true => by decide +kernel) b).1

/-- USB low-speed transmitter: SYNC, PID, two data bytes, CRC16, bit stuffing and end of packet on
D+ and D-, clock by clock, with both lines driven or both let go. -/
theorem rtl_usb_tx (b : BitVec 8) :
    (fromReset (usbBoot b) x y usbBus 1200).1.map usbLines = (usbTxWave (usbSyms b) 1200).map usbDrives := by
  rw [(fromReset_eq _ _ rfl x y _ _).1, usb_tx_boot b]

end Rtl.Chip
