import Corollary.Lanes.Trace
import Corollary.Programs.Usb

/-!
# Low-speed USB in both directions

USB at 1.5 Mbit/s uses two wires, D+ and D-, that nearly always have opposite levels. The two states
are called J (idle) and K, and both wires low is SE0, which ends a packet. The bits are sent as
changes: a 0 changes the state and a 1 keeps it (that's *NRZI*). After six ones in a row the sender
puts in a 0, so that there are always enough changes to stay in step (that's *bit stuffing*). A
packet starts with a fixed pattern (SYNC) and a byte that says what it is (PID), and a data packet
ends with a 16-bit CRC.

Three programs share the memory here, all from `Corollary.Programs.Usb` and ported from
Pico-PIO-USB: the transmitter on machine 0, the edge detector on machine 1 and the NRZI decoder on
machine 2. The packets are DATA0 with two data bytes. The first one goes over all 256 values and the
second is 0x5A, so the stuffing and the CRC change with the first.

* `usb_tx_bus`: started by the host, the transmitter drives J for 20 cycles and then every symbol
  that the encoder asks for (`usbDataSymbols`: SYNC, PID, data, CRC16, stuffed and as NRZI) for
  exactly one bit time, 16 cycles, then SE0 for two bit times and J for one, and then lets go of the
  wires.
* `usb_loopback`: with D+ and D- wired back to the receiver's pins, the bytes that the host reads
  from the decoder are the bytes of the packet with the stuffed bits taken out again. The interrupt
  flags show the transmitter's end of packet (0) and the receiver's start (3) and end (2).
* `usb_rx_nominal`, `usb_rx_fast`, `usb_rx_slow`: the receiver alone gets the bytes of the packet
  when a bit takes 16, 15.76 and 16.24 cycles. A low-speed device may be 1.5 % off, and that's these
  two. `usb_rx_margin_fast` and `usb_rx_margin_slow` are twice as far off, 15.5 and 16.5 cycles or
  3.1 %.
* `usb_rx_stuffing`: a DATA1 packet with the data `FF FF`, which needs five stuffed bits, comes
  through.

The host reads a packet as `host/corollary_host.py` does. The decoder's SMn_ADDR register says how
many bits are left in its input shift register, a `push` that the host has it execute moves them to
the RX FIFO, and then the host pops the words. The decoder also takes one bit during the end of the
packet, and the host drops the last group if it has fewer than eight bits. `Corollary.Programs.Usb`
checks the CRC16 itself against the published value (`crc16_check_vector`, `crc16_residual`).

For the theorems over all 256 bytes Lean's kernel runs the packed chip model of `Corollary.Lanes`,
in two groups of bytes for the receiver and four for the transmitter (`usbRecv_of_check`,
`usbSend_of_check`). What it evaluates uses the encoder written by recursion and the registers of
the decoder. The lemmas before that connect them to the encoder in `Corollary.Programs.Usb` and to
what the host reads.
-/

namespace Corollary.Proofs

open Programs

/-- The data of the packet: `b` and then a fixed byte. -/
def usbPayload (b : BitVec 8) : List (BitVec 8) := [b, 0x5A]

/-- The symbols on the bus of the DATA0 packet with the payload `usbPayload b`. -/
def usbSyms (b : BitVec 8) : List UsbSym := usbDataSymbols usbPidData0 (usbPayload b)

/-- The bytes of a data packet before stuffing: SYNC, PID, data, CRC16. -/
def usbPacketBytes (pid : BitVec 4) (payload : List (BitVec 8)) : List (BitVec 8) :=
  bytesOfBitsLsb (usbDataPacketBits pid payload)

/-- The transmitter at its place in the program memory. -/
def usbTxAt : Firmware := usbTx.at usbTxOrigin
/-- The edge detector at its place in the program memory. -/
def usbEdgeAt : Firmware := usbEdge.at usbEdgeOrigin
/-- The decoder at its place in the program memory. -/
def usbDecAt : Firmware := usbDec.at usbDecOrigin

/-- D+ and D- of the transmitter, wired back to the receiver's pins. With both drivers off, D+ is
pulled down and D- up, so an idle bus is J. -/
def usbBus : Env := .loopbackPulled [(usbTxDp, usbRxDp), (usbTxDm, usbRxDm)] [usbTxDp]

/-- All three programs loaded, the bus settled for a few cycles in `idle`, and the receiver's two
machines switched on. -/
def usbArmed (idle : Env) : ChipState :=
  let st := applyWrites {} (loadOps usbTxSm usbTxAt ++ loadOps usbEdgeSm usbEdgeAt ++ loadOps usbDecSm usbDecAt)
  let st := (runCollect st idle 8).2.1
  enable st ((1 <<< usbEdgeSm) ||| (1 <<< usbDecSm))

/-- Send a packet through the loopback: queue its code words while the transmitter is off, have it
execute the jump to `start`, switch it on, and run `n` cycles. -/
def usbSend (pid : BitVec 4) (payload : List (BitVec 8)) (n : Nat) : List ChipOut × ChipState :=
  let st := (runCollect (usbArmed usbBus) usbBus 40).2.1
  let st := (usbDataTxWords pid payload).foldl (fun st w => push st usbTxSm w) st
  let st := st.hostWrite (Reg.smInstr usbTxSm) (Reg.instrWord (.jmp .always 4))
  let st := (st.step 0 none).1
  let st := enable st ((1 <<< usbTxSm) ||| (1 <<< usbEdgeSm) ||| (1 <<< usbDecSm))
  let (outs, st, _) := runCollect st usbBus n
  (outs, st)

/-- What the transmitter does with the two wires in every cycle: the symbol that it drives, or
`none` if it has let go. -/
def usbBusTrace (outs : List ChipOut) : List (Option UsbSym) :=
  outs.map fun o =>
    if o.uioOe.getLsbD usbTxDp then some ⟨o.uioOut.getLsbD usbTxDp, o.uioOut.getLsbD usbTxDm⟩ else none

/-- What `n` cycles should look like: one cycle with the wires let go, J while the drivers come on
and the first code is read, each symbol for one bit time, the end of the packet, and then nothing. -/
def usbTxWave (syms : List UsbSym) (n : Nat) : List (Option UsbSym) :=
  let bit := usbBitCycles
  let lead := usbTxDiv * (1 + usbTxExecPerBit)
  let body := [none] ++ List.replicate lead (some usbJ) ++
    syms.flatMap (fun s => List.replicate bit (some s)) ++
    List.replicate (2 * bit) (some usbSE0) ++ List.replicate bit (some usbJ)
  body ++ List.replicate (n - body.length) none

/-- What the host reads after a packet, as bytes: the bit count from SMn_ADDR, a `push`, and then
every word in the RX FIFO. -/
def usbHostCollect (st : ChipState) : List (BitVec 8) :=
  let (addr, st) := st.hostRead (Reg.smAddr usbDecSm)
  let k := ((addr >>> 8) &&& 0x3F).toNat
  let st := st.hostWrite (Reg.smInstr usbDecSm) (Reg.instrWord (.push false false 0))
  let st := (st.step 0 none).1
  let n := (st.sm usbDecSm).rx.level
  let (words, _) := (List.range n).foldl
    (fun (ws, st) _ => let (v, st) := st.hostRead (Reg.rxf usbDecSm); (ws ++ [v], st)) (([] : List Word), st)
  bytesOfBitsLsb (usbRxBits words.dropLast (words.getLastD 0) k)

/-- The levels at the pads when the receiver's D+ and D- have a symbol and everything else is high. -/
def usbSymPads (s : UsbSym) : BitVec 20 :=
  let base := BitVec.allOnes 20 &&& ~~~(((1 : BitVec 20) <<< usbRxDp) ||| ((1 : BitVec 20) <<< usbRxDm))
  base ||| (if s.dp then (1 : BitVec 20) <<< usbRxDp else 0) ||| (if s.dm then (1 : BitVec 20) <<< usbRxDm else 0)

/-- A sender with a clock of its own. Symbol `k` starts at cycle `t0 + k * centi / 100`, so a bit
takes `centi / 100` cycles on average. Before and after the packet the bus is idle. -/
def usbDriftEnv (t0 centi : Nat) (syms : List UsbSym) : Env :=
  .stimulus ((0, usbSymPads usbJ) :: (syms ++ [usbJ]).zipIdx.map fun (s, k) => (t0 + k * centi / 100, usbSymPads s))

/-- The receiver after a packet from a sender whose bits take `centi / 100` cycles. -/
def usbRecv (centi : Nat) (pid : BitVec 4) (payload : List (BitVec 8)) : ChipState :=
  let syms := usbDataSymbols pid payload ++ usbEop
  let st := usbArmed (.stimulus [(0, usbSymPads usbJ)])
  (runCollect st (usbDriftEnv 30 centi syms) (30 + syms.length * centi / 100 + 200)).2.1

/-- The host reads the bytes of the packet, and the interrupt flags show its start (3) and its end
(2). -/
def usbRxDone (st : ChipState) (pid : BitVec 4) (payload : List (BitVec 8)) : Bool :=
  usbHostCollect st == usbPacketBytes pid payload && st.shared.irq == 0x0C

/-! ## The encoder by recursion -/

/-- `usbStuff` after `n` ones in a row, by recursion on the bits. -/
def usbStuffFrom : List Bool → Nat → List Bool
  | [], _ => []
  | false :: l, _ => false :: usbStuffFrom l 0
  | true :: l, n =>
      match Nat.beq n 5 with
      | true => true :: false :: usbStuffFrom l 0
      | false => true :: usbStuffFrom l (n + 1)

/-- `usbStuffFrom` is the bit stuffing of the encoder. -/
theorem usbStuff_eq (bits : List Bool) : usbStuff bits = usbStuffFrom bits 0 := by
  have key : ∀ (l acc : List Bool) (n : Nat), (l.foldl (fun (acc, ones) b =>
      let ones := if b then ones + 1 else 0
      if ones = 6 then (acc ++ [b, false], 0) else (acc ++ [b], ones)) (acc, n)).1 = acc ++ usbStuffFrom l n := by
    intro l
    induction l with
    | nil => intro acc n; simp [usbStuffFrom]
    | cons b l ih =>
        intro acc n
        rw [List.foldl_cons]
        cases b
        · simp [usbStuffFrom, ih]
        · by_cases h : n = 5
          · subst h; simp [usbStuffFrom, ih]
          · have h1 : Nat.beq n 5 = false := by
              cases hb : Nat.beq n 5
              · rfl
              · exact absurd (Nat.eq_of_beq_eq_true hb) h
            simp [usbStuffFrom, ih, h, h1]
  exact key bits [] 0

/-- The level of D+ in the symbols for these bits, after a symbol with D+ at `k`. -/
def usbNrziFrom : List Bool → Bool → List Bool
  | [], _ => []
  | true :: l, k => k :: usbNrziFrom l k
  | false :: l, true => false :: usbNrziFrom l false
  | false :: l, false => true :: usbNrziFrom l true

/-- The symbol with D+ at the level `k` and D- at the opposite one. -/
def usbData (k : Bool) : UsbSym := ⟨k, !k⟩

/-- `usbNrziFrom` is the NRZI of the encoder. -/
theorem usbNrzi_eq (bits : List Bool) : usbNrzi bits = (usbNrziFrom bits false).map usbData := by
  have key : ∀ (l : List Bool) (acc : List UsbSym) (k : Bool), (l.foldl (fun (acc, cur) b =>
      let s := if b then cur else UsbSym.flip cur
      (acc ++ [s], s)) (acc, usbData k)).1 = acc ++ (usbNrziFrom l k).map usbData := by
    intro l
    induction l with
    | nil => intro acc k; simp [usbNrziFrom]
    | cons b l ih =>
        intro acc k
        rw [List.foldl_cons]
        cases b
        · have : (usbData k).flip = usbData (!k) := by cases k <;> rfl
          simp only [Bool.false_eq_true, ite_false, this, ih]
          cases k <;> simp [usbNrziFrom]
        · simp only [ite_true, ih, usbNrziFrom]
          simp
  exact key bits [] false

/-- The CRC16 register, as a number, after the bits. It's evaluated at every bit. -/
def usbCrcFrom : List Bool → Nat → Nat
  | [], c => c
  | b :: l, c =>
      match Bool.xor b (Nat.beq (Nat.mod c 2) 1) with
      | false => Lanes.force (Nat.div c 2) fun c => usbCrcFrom l c
      | true => Lanes.force (Nat.xor (Nat.div c 2) 0xA001) fun c => usbCrcFrom l c

/-- Comparing two numbers with `Nat.beq`, which Lean's kernel does in one step. -/
theorem natBeq_eq (a b : Nat) : Nat.beq a b = decide (a = b) := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]

/-- `usbCrcFrom` is the register of the encoder's CRC16. -/
theorem usbCrcFrom_eq : ∀ (l : List Bool) (crc : BitVec 16), usbCrcFrom l crc.toNat = (l.foldl crc16Step crc).toNat
  | [], _ => rfl
  | b :: l, crc => by
      have h : crc.getLsbD 0 = Nat.beq (Nat.mod crc.toNat 2) 1 := by
        rw [natBeq_eq]
        exact Nat.testBit_zero _
      rw [List.foldl_cons, ← usbCrcFrom_eq l, usbCrcFrom, crc16Step, h]
      cases b <;> cases Nat.beq (Nat.mod crc.toNat 2) 1 <;> simp only [Bool.xor, bne, Lanes.force_eq] <;>
        simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] <;> rfl

/-- The encoder's CRC16 is what `usbCrcFrom` gives if it begins with 0xFFFF, with every bit
inverted. -/
theorem crc16_eq (bits : List Bool) : crc16 bits = ~~~(BitVec.ofNat 16 (usbCrcFrom bits 0xFFFF)) := by
  have := usbCrcFrom_eq bits 0xFFFF
  rw [show ((0xFFFF : BitVec 16)).toNat = 0xFFFF from rfl] at this
  rw [crc16, this, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## What the host reads -/

/-- Stepping one machine leaves the others as they are. -/
theorem stepSM_sm_ne (st : ChipState) (view : Word) {i j : Nat} (h : i ≠ j) : (st.stepSM view i).sm j = st.sm j := by
  simp [ChipState.stepSM, ChipState.setSM, ChipState.sm, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne h]

/-- Stepping a machine keeps the number of machines. -/
theorem stepSM_size (st : ChipState) (view : Word) (i : Nat) : (st.stepSM view i).sms.size = st.sms.size := by
  simp [ChipState.stepSM, ChipState.setSM]

/-- If a machine executes a `push` that the host asked for, and there is room, its ISR is behind the
other words in the RX FIFO. -/
theorem tick_push_rx (cfg : SMConfig) (smId : Nat) (env : SMEnv) (sh : Shared) (s : SMState) (h : s.hostExec = true)
    (hp : s.execPending = some ((Reg.instrWord (.push false false 0)).extractLsb' 0 16)) (hf : s.rx.isFull = false) :
    (SM.tick cfg smId env sh s).1.rx = s.rx.push s.isr := by
  have hw : decode ((Reg.instrWord (.push false false 0)).extractLsb' 0 16) = { ds := 0, op := .push false false 0 } := by decide
  have hr : (autopullRefill cfg s).rx = s.rx ∧ (autopullRefill cfg s).isr = s.isr := by
    rw [autopullRefill]; split <;> exact ⟨rfl, rfl⟩
  have he : execOp cfg smId env sh (autopullRefill cfg s) (.push false false 0) =
      { s := { autopullRefill cfg s with isr := 0, isrCnt := 0, rx := s.rx.push s.isr }, sh := sh } := by
    simp [execOp, execPush, hr.1, hr.2, hf]
  simp only [SM.tick, h, SMState.currentWord, hp, hw]
  simp only [not_true_eq_false, and_false, Bool.false_eq_true, ite_false, he]

/-- If the host has asked for an instruction, the RX FIFO after the machine's clock is the one that
`SM.tick` leaves. -/
theorem stepSM_rx (st : ChipState) (view : Word) (i : Nat) (hi : i < st.sms.size) (h : (st.sm i).hostExec = true) :
    ((st.stepSM view i).sm i).rx = (SM.tick (st.cfg i) i { pinsIn := view, imem := st.imemFn } st.shared (st.sm i)).1.rx := by
  simp only [ChipState.stepSM, h, Bool.true_or, ite_true]
  simp [ChipState.setSM, ChipState.sm, hi]

/-- In a clock without a host operation, the machines are what the steps of the three leave. -/
theorem step_sm (st : ChipState) (pads : BitVec 20) (i : Nat) : (st.step pads none).1.sm i =
    (((st.stepSM st.pinsView 0).stepSM st.pinsView 1).stepSM st.pinsView 2).sm i := by
  rw [Lanes.step_eq_clocks _ _ _ (fun r => by simp)]; rfl

/-- A clock without a host operation keeps the number of machines. -/
theorem step_size (st : ChipState) (pads : BitVec 20) : (st.step pads none).1.sms.size = st.sms.size := by
  rw [Lanes.step_eq_clocks _ _ _ (fun r => by simp)]
  exact (stepSM_size _ _ _).trans ((stepSM_size _ _ _).trans (stepSM_size _ _ _))

/-- The RX FIFO of the decoder after the cycle in which it executes the host's `push`. -/
theorem push_rx {st : ChipState} (h3 : st.sms.size = numSM) (hf : (st.sm usbDecSm).rx.isFull = false) :
    (((st.setSM usbDecSm { st.sm usbDecSm with
      execPending := some ((Reg.instrWord (.push false false 0)).extractLsb' 0 16), hostExec := true }).step 0 none).1.sm
        usbDecSm).rx = (st.sm usbDecSm).rx.push (st.sm usbDecSm).isr := by
  have hlt : usbDecSm < st.sms.size := by rw [h3]; decide
  have h2 : (st.setSM usbDecSm { st.sm usbDecSm with
      execPending := some ((Reg.instrWord (.push false false 0)).extractLsb' 0 16), hostExec := true }).sm usbDecSm =
      { st.sm usbDecSm with
        execPending := some ((Reg.instrWord (.push false false 0)).extractLsb' 0 16), hostExec := true } := by
    simp [ChipState.setSM, ChipState.sm, hlt]
  have h1 : (st.setSM usbDecSm { st.sm usbDecSm with
      execPending := some ((Reg.instrWord (.push false false 0)).extractLsb' 0 16), hostExec := true }).sms.size = numSM := by
    simp [ChipState.setSM, h3]
  generalize st.setSM usbDecSm { st.sm usbDecSm with
    execPending := some ((Reg.instrWord (.push false false 0)).extractLsb' 0 16), hostExec := true } = st1 at h1 h2 ⊢
  rw [step_sm]
  generalize st1.pinsView = V
  have h4 : ((st1.stepSM V 0).stepSM V 1).sm usbDecSm = st1.sm usbDecSm := by
    rw [stepSM_sm_ne _ _ (by decide), stepSM_sm_ne _ _ (by decide)]
  have h5 : usbDecSm < ((st1.stepSM V 0).stepSM V 1).sms.size := by rw [stepSM_size, stepSM_size, h1]; decide
  have h6 := stepSM_rx ((st1.stepSM V 0).stepSM V 1) V usbDecSm h5 (by rw [h4, h2])
  rw [h4, h2] at h6
  exact h6.trans (tick_push_rx _ _ _ _ _ rfl rfl hf)

/-- Reading the RX FIFO of the decoder until it is empty gives its words in order. -/
theorem usbPops : ∀ (l : List Nat) (st : ChipState) (ws : List Word), st.sms.size = numSM →
    l.length = (st.sm usbDecSm).rx.data.length →
    (l.foldl (fun (ws, st) _ => let (v, st) := st.hostRead (Reg.rxf usbDecSm); (ws ++ [v], st)) (ws, st)).1 =
      ws ++ (st.sm usbDecSm).rx.data
  | [], st, ws, _, h => by simp [List.length_eq_zero_iff.mp h.symm]
  | i :: l, st, ws, h3, h => by
      match hd : (st.sm usbDecSm).rx.data with
      | [] => simp [hd] at h
      | v :: rest =>
          have hr : st.hostRead (Reg.rxf usbDecSm) =
              (v, st.setSM usbDecSm { st.sm usbDecSm with rx := { data := rest } }) := by
            have : st.hostRead (Reg.rxf usbDecSm) = if (st.sm usbDecSm).rx.isEmpty then
                (0, st.setSM usbDecSm { st.sm usbDecSm with rxUnder := true })
              else ((st.sm usbDecSm).rx.peek, st.setSM usbDecSm { st.sm usbDecSm with rx := (st.sm usbDecSm).rx.drop }) := rfl
            rw [this]
            simp [Fifo.isEmpty, Fifo.peek, Fifo.drop, hd]
          have hs : (st.setSM usbDecSm { st.sm usbDecSm with rx := { data := rest } }).sm usbDecSm =
              { st.sm usbDecSm with rx := { data := rest } } := by
            have : usbDecSm < st.sms.size := by rw [h3]; decide
            simp [ChipState.setSM, ChipState.sm, this]
          simp only [List.foldl_cons, hr]
          have := usbPops l (st.setSM usbDecSm { st.sm usbDecSm with rx := { data := rest } }) (ws ++ [v])
            (by simp [ChipState.setSM, h3]) (by rw [hs]; simpa [hd] using h)
          rw [hs] at this
          rw [this]
          simp

/-- Bits 8 to 13 of SMn_ADDR are the number of bits in the ISR. -/
theorem addr_count {c : Nat} (hc : c < 64) (p : BitVec 5) (o : Nat) :
    (((p.setWidth 32 ||| (BitVec.ofNat 32 c <<< 8) ||| (BitVec.ofNat 32 o <<< 16)) >>> 8) &&& 0x3F).toNat = c := by
  have : ((p.setWidth 32 ||| (BitVec.ofNat 32 c <<< 8) ||| (BitVec.ofNat 32 o <<< 16)) >>> 8) &&& 0x3F = BitVec.ofNat 32 c := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h63 : ∀ i, i < 32 → (0x3F : BitVec 32).getLsbD i = decide (i < 6) := by decide
    have hc' : ∀ i, 6 ≤ i → c.testBit i = false := fun i h =>
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) h : 2 ^ 6 ≤ 2 ^ i))
    rw [BitVec.getLsbD_and, h63 i hi]
    by_cases h6 : i < 6
    · have hp : p.getLsbD (8 + i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
      simp [h6, hi, hp, show 8 + i < 32 by omega, show ¬ 8 + i < 8 by omega, show 8 + i < 16 by omega]
    · rw [BitVec.getLsbD_ofNat, hc' i (by omega)]; simp [h6]
  rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- What the host reads after a packet, from the registers of the decoder. -/
theorem usbHostCollect_eq {st : ChipState} (h3 : st.sms.size = numSM) (hf : (st.sm usbDecSm).rx.data.length < fifoDepth)
    (hc : (st.sm usbDecSm).isrCnt < 64) :
    usbHostCollect st = bytesOfBitsLsb (usbRxBits (st.sm usbDecSm).rx.data (st.sm usbDecSm).isr (st.sm usbDecSm).isrCnt) := by
  have h1 : st.hostRead (Reg.smAddr usbDecSm) = ((st.sm usbDecSm).pc.setWidth 32 |||
      (BitVec.ofNat 32 (st.sm usbDecSm).isrCnt <<< 8) ||| (BitVec.ofNat 32 (st.sm usbDecSm).osrCnt <<< 16), st) := rfl
  have h2 : ∀ (v : Word), st.hostWrite (Reg.smInstr usbDecSm) v =
      st.setSM usbDecSm { st.sm usbDecSm with execPending := some (v.extractLsb' 0 16), hostExec := true } := fun v => rfl
  have hp := push_rx h3 (by simpa [Fifo.isFull] using hf)
  have hz := (step_size (st.setSM usbDecSm { st.sm usbDecSm with
    execPending := some ((Reg.instrWord (.push false false 0)).extractLsb' 0 16), hostExec := true }) 0).trans
      (show (st.sms.setIfInBounds _ _).size = numSM by rw [Array.size_setIfInBounds, h3])
  simp only [usbHostCollect, h1, h2, addr_count hc]
  generalize ((st.setSM usbDecSm { st.sm usbDecSm with
    execPending := some ((Reg.instrWord (.push false false 0)).extractLsb' 0 16), hostExec := true }).step 0 none).1 = st2 at hp hz ⊢
  have hw := usbPops (List.range (st2.sm usbDecSm).rx.level) st2 [] hz (by simp [Fifo.level])
  simp only at hw
  rw [hw, hp]
  simp [Fifo.push]

/-! ## Bytes from bits -/

/-- The bits of a concatenation, the lowest first, are those of the lower part and then those of the
upper one. -/
theorem lsbBits_append {m n : Nat} (hi : BitVec m) (lo : BitVec n) : lsbBits (hi ++ lo) = lsbBits lo ++ lsbBits hi := by
  apply List.ext_getElem
  · simp [lsbBits]; omega
  · intro i h1 h2
    simp only [lsbBits, List.length_map, List.length_range] at h1
    rw [List.getElem_append]
    simp only [lsbBits, List.length_map, List.length_range, List.getElem_map, List.getElem_range, BitVec.getLsbD_append]
    split <;> simp [*]

/-- The bits of a byte in front of other bits give one more byte in front. -/
theorem bytesOfBitsLsb_cons (b : BitVec 8) (bits : List Bool) :
    bytesOfBitsLsb (lsbBits b ++ bits) = b :: bytesOfBitsLsb bits := by
  have hl : (lsbBits b ++ bits).length / 8 = bits.length / 8 + 1 := by
    simp only [lsbBits, List.length_append, List.length_map, List.length_range]; omega
  have h0 : ∀ i, i < 8 → (lsbBits b ++ bits).getD (8 * 0 + i) false = b.getLsbD i := by
    intro i hi
    rw [Nat.mul_zero, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa [lsbBits] using hi)]
    simp [lsbBits, hi]
  have h1 : ∀ j i, (lsbBits b ++ bits).getD (8 * (j + 1) + i) false = bits.getD (8 * j + i) false := by
    intro j i
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp only [lsbBits, List.length_map, List.length_range]; omega),
      List.getD_eq_getElem?_getD]
    congr 2
    simp only [lsbBits, List.length_map, List.length_range]; omega
  have key : ∀ b : BitVec 8, (List.range 8).foldl
      (fun (acc : BitVec 8) i => if b.getLsbD i then acc ||| (1 <<< i) else acc) 0 = b := by
    decide +kernel
  rw [bytesOfBitsLsb, hl, List.range_succ_eq_map (n := bits.length / 8), List.map_cons, List.map_map]
  refine List.cons_eq_cons.mpr ⟨?_, ?_⟩
  · refine Eq.trans ?_ (key b)
    show List.foldl _ 0 [0, 1, 2, 3, 4, 5, 6, 7] = List.foldl _ 0 [0, 1, 2, 3, 4, 5, 6, 7]
    simp only [List.foldl_cons, List.foldl_nil, h0 0 (by decide), h0 1 (by decide), h0 2 (by decide), h0 3 (by decide),
      h0 4 (by decide), h0 5 (by decide), h0 6 (by decide), h0 7 (by decide)]
  · rw [bytesOfBitsLsb]
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_def, Nat.succ_eq_add_one, h1]

/-- Fewer than eight bits give no byte. -/
theorem bytesOfBitsLsb_short {bits : List Bool} (h : bits.length < 8) : bytesOfBitsLsb bits = [] := by
  rw [bytesOfBitsLsb, Nat.div_eq_of_lt h]; rfl

/-- A packet with two payload bytes has six bytes: the sync byte, the one with the packet ID, the
two payload bytes, and the CRC16 with its low byte first. -/
theorem usbPacketBytes_eq (pid : BitVec 4) (p q : BitVec 8) : usbPacketBytes pid [p, q] =
    [usbSync, usbPidByte pid, p, q, (crc16 (bytesBitsLsb [p, q])).extractLsb' 0 8, (crc16 (bytesBitsLsb [p, q])).extractLsb' 8 8] := by
  have h : ∀ c : BitVec 16, lsbBits c = lsbBits (c.extractLsb' 0 8) ++ lsbBits (c.extractLsb' 8 8) := by
    intro c
    rw [← lsbBits_append]
    congr 1
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases h8 : i < 8
    · simp [h8]
    · simp [h8, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
  rw [usbPacketBytes, usbDataPacketBits]
  simp only [h (crc16 (bytesBitsLsb [p, q]))]
  rw [show bytesBitsLsb [p, q] = lsbBits p ++ (lsbBits q ++ []) from rfl]
  simp only [List.append_assoc, List.append_nil, bytesOfBitsLsb_cons]
  congr 6
  exact (congrArg bytesOfBitsLsb (List.append_nil _).symm).trans
    ((bytesOfBitsLsb_cons _ []).trans (by rw [bytesOfBitsLsb_short (by decide)]))

/-- What the decoder holds after a packet with two payload bytes gives its bytes: one full word, and
seventeen bits of the next one, the last of them recorded during the end of packet. -/
theorem usbRx_bytes (pid : BitVec 4) (p q : BitVec 8) (isr : Word) (h : isr.extractLsb' 15 16 = crc16 (bytesBitsLsb [p, q])) :
    bytesOfBitsLsb (usbRxBits [q ++ (p ++ (usbPidByte pid ++ usbSync))] isr 17) = usbPacketBytes pid [p, q] := by
  have h1 : (List.range 17).map (fun i => isr.getLsbD (32 - 17 + i)) =
      lsbBits (isr.extractLsb' 15 8) ++ (lsbBits (isr.extractLsb' 23 8) ++ [isr.getLsbD 31]) := by
    rw [show (List.range 17) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] from rfl]
    simp only [lsbBits, show (List.range 8) = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.map_cons, List.map_nil,
      BitVec.getLsbD_extractLsb', List.cons_append, List.nil_append]
    rfl
  have h2 : (List.range 32).map (q ++ (p ++ (usbPidByte pid ++ usbSync)) : BitVec 32).getLsbD =
      lsbBits usbSync ++ (lsbBits (usbPidByte pid) ++ (lsbBits p ++ lsbBits q)) := by
    have : (List.range 32).map (q ++ (p ++ (usbPidByte pid ++ usbSync)) : BitVec 32).getLsbD =
        lsbBits (q ++ (p ++ (usbPidByte pid ++ usbSync))) := rfl
    rw [this, lsbBits_append, lsbBits_append, lsbBits_append]
    simp only [List.append_assoc]
  rw [usbPacketBytes_eq, ← h, usbRxBits, h1]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h2, List.append_assoc, bytesOfBitsLsb_cons]
  rw [bytesOfBitsLsb_short (by simp)]
  congr 5
  · apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 16 by omega]
  · congr 1
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show 8 + i < 16 by omega, ← Nat.add_assoc]

/-! ## The receiver -/

/-- D+ in the symbols of a DATA packet, by recursion. -/
def usbLevels (pid : BitVec 4) (payload : List (BitVec 8)) : List Bool :=
  usbNrziFrom (usbStuffFrom (lsbBits usbSync ++ (lsbBits (usbPidByte pid) ++ (bytesBitsLsb payload ++
    lsbBits (~~~(BitVec.ofNat 16 (usbCrcFrom (bytesBitsLsb payload) 0xFFFF)))))) 0) false

/-- The symbols of a DATA packet are J and K as `usbLevels` has them. -/
theorem usbDataSymbols_eq (pid : BitVec 4) (payload : List (BitVec 8)) :
    usbDataSymbols pid payload = (usbLevels pid payload).map usbData := by
  rw [usbDataSymbols, usbNrzi_eq, usbStuff_eq, usbDataPacketBits, usbLevels, crc16_eq]
  simp only [List.append_assoc]

/-- The stimulus of `usbDriftEnv` for the symbols with D+ at these levels, from `c` hundredths of a
cycle after the start. -/
def usbSchedFrom (centi : Nat) : List Bool → Nat → List (Nat × BitVec 20)
  | [], c => [(Nat.div c 100, usbSymPads usbSE0), (Nat.div (Nat.add c centi) 100, usbSymPads usbSE0),
      (Nat.div (Nat.add c (Nat.mul 2 centi)) 100, usbSymPads usbJ), (Nat.div (Nat.add c (Nat.mul 3 centi)) 100, usbSymPads usbJ)]
  | k :: l, c => Lanes.force (Nat.div c 100) fun t => Lanes.force (Nat.add c centi) fun c =>
      (t, usbSymPads (usbData k)) :: usbSchedFrom centi l c

/-- `usbSchedFrom` gives the times and pads of `usbDriftEnv`, from symbol `n` on. -/
theorem usbSchedFrom_eq (centi : Nat) : ∀ (l : List Bool) (n : Nat), usbSchedFrom centi l (3000 + n * centi) =
    (((l.map usbData ++ usbEop) ++ [usbJ]).zipIdx n).map fun (s, k) => (30 + k * centi / 100, usbSymPads s)
  | [], n => by
      have h : ∀ j, (3000 + n * centi + j * centi) / 100 = 30 + (n + j) * centi / 100 := by
        intro j; rw [Nat.add_mul]; omega
      have h0 := h 0
      have h1 := h 1
      rw [Nat.zero_mul, Nat.add_zero, Nat.add_zero] at h0
      rw [Nat.one_mul] at h1
      show [((3000 + n * centi) / 100, usbSymPads usbSE0), ((3000 + n * centi + centi) / 100, usbSymPads usbSE0),
        ((3000 + n * centi + 2 * centi) / 100, usbSymPads usbJ), ((3000 + n * centi + 3 * centi) / 100, usbSymPads usbJ)] = _
      rw [h0, h1, h 2, h 3]
      rfl
  | k :: l, n => by
      have h : Nat.div (3000 + n * centi) 100 = 30 + n * centi / 100 := by
        show (3000 + n * centi) / 100 = _; omega
      have e1 : Nat.add (3000 + n * centi) centi = 3000 + (n + 1) * centi := by
        show 3000 + n * centi + centi = _; rw [Nat.add_mul]; omega
      simp only [usbSchedFrom, Lanes.force_eq, h, e1, usbSchedFrom_eq centi l (n + 1), List.map_cons, List.cons_append,
        List.zipIdx_cons]

/-- The stimulus of `usbRecv`, by recursion. -/
def usbSched (centi : Nat) (pid : BitVec 4) (payload : List (BitVec 8)) : List (Nat × BitVec 20) :=
  (0, usbSymPads usbJ) :: usbSchedFrom centi (usbLevels pid payload) 3000

/-- How many cycles `usbRecv` runs, by recursion. -/
def usbCycles (centi : Nat) (pid : BitVec 4) (payload : List (BitVec 8)) : Nat :=
  30 + ((usbLevels pid payload).length + 3) * centi / 100 + 200

/-- `usbRecv` is the run with the stimulus `usbSched` for `usbCycles` cycles. Both are written by
recursion, which the kernel can compute. -/
theorem usbRecv_eq (centi : Nat) (pid : BitVec 4) (payload : List (BitVec 8)) : usbRecv centi pid payload =
    (runCollect (usbArmed (.stimulus [(0, usbSymPads usbJ)])) (.stimulus (usbSched centi pid payload))
      (usbCycles centi pid payload)).2.1 := by
  have h := usbSchedFrom_eq centi (usbLevels pid payload) 0
  rw [Nat.zero_mul] at h
  rw [usbSched, h, usbCycles, usbRecv, usbDataSymbols_eq]
  simp only [usbDriftEnv, List.length_append, List.length_map]
  rfl

/-- Whether the decoder has the packet with the data `p`, `q`, its last bits still in the input
shift register, and the interrupt flags are `irq`. -/
def usbHolds (pid : BitVec 4) (p q : BitVec 8) (irq : BitVec 8) (st : ChipState) : Bool :=
  Nat.beq st.sms.size 3 && st.shared.irq == irq &&
    (match st.sm usbDecSm with
      | s => s.rx.data == [q ++ (p ++ (usbPidByte pid ++ usbSync))] && Nat.beq s.isrCnt 17 &&
          s.isr.extractLsb' 15 16 == ~~~(BitVec.ofNat 16 (usbCrcFrom (bytesBitsLsb [p, q]) 0xFFFF)))

/-- If `usbHolds` is true, the host reads the bytes of the packet, and the interrupt flags are
`irq`. -/
theorem usbHolds_sound {pid : BitVec 4} {p q irq : BitVec 8} {st : ChipState} (h : usbHolds pid p q irq st = true) :
    usbHostCollect st = usbPacketBytes pid [p, q] ∧ st.shared.irq = irq := by
  simp only [usbHolds, Bool.and_eq_true, beq_iff_eq, Nat.beq_eq, ← crc16_eq] at h
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := h
  refine ⟨?_, h2⟩
  rw [usbHostCollect_eq h1 (by rw [h3]; exact (by decide : 1 < fifoDepth)) (by rw [h4]; decide), h3, h4]
  exact usbRx_bytes pid p q _ h5

-- the kernel evaluates the runs, and the elaborator must not try to
attribute [local irreducible] runCollect ChipState.step ChipState.hostWrite
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- one evaluation at a time, so that their memory does not add up
set_option Elab.async false
/-- Takes the next symbol of every lane, and calls `k` with their pads in one packed number and with
the symbols that are left. A lane that has no symbol any more gets J, the idle level. -/
def usbHeads {β : Type _} : List (List Nat) → (Nat → List (List Nat) → β) → β
  | [], k => k 0 []
  | [] :: ls, k => usbHeads ls fun E ls =>
      Lanes.force (Nat.add (usbSymPads usbJ).toNat (Nat.mul 0x10000000000000000 E)) fun E => k E ([] :: ls)
  | (x :: l) :: ls, k => usbHeads ls fun E ls => Lanes.force (Nat.add x (Nat.mul 0x10000000000000000 E)) fun E => k E (l :: ls)

/-- The next `n` symbols of every lane, as runs of constant pads. The first one starts at `c`
hundredths of a cycle. -/
def usbStretches (centi : Nat) : Nat → Nat → List (List Nat) → List (Nat × Nat)
  | 0, _, _ => []
  | n + 1, c, ls => usbHeads ls fun E ls => Lanes.force (Nat.add c centi) fun c' =>
      Lanes.force (Nat.sub (Nat.div c' 100) (Nat.div c 100)) fun k => (k, E) :: usbStretches centi n c' ls

/-- The stimulus of `usbRecv` in every lane, for `Lanes.check`. The packets have between `m` and
`m + d` symbols. -/
def usbSegs (w centi m d : Nat) (levels : Nat → List Bool) : List (List (Nat × Nat)) :=
  let J := Lanes.rep (Lanes.ones (2 ^ w)) (usbSymPads usbJ)
  let N := fun m => 30 + (m + 3) * centi / 100 + 200
  ((30, J) :: (usbStretches centi (m + d + 3) 3000 ((List.range (2 ^ w)).map fun a =>
      (levels a).map (fun k => (usbSymPads (usbData k)).toNat) ++ [(usbSymPads usbSE0).toNat, (usbSymPads usbSE0).toNat]) ++
    [(N m + 200 - N (m + d), J)])) :: (List.range d).map fun i => [(N (m + i + 1) - N (m + i), J)]

/-- One evaluation of `usbRecv` for every `b`, with the payload `p b`, `q b` and between `m` and
`m + d` symbols: whether the decoder has the packet at the end, in every lane. -/
def usbRecvCheck {w : Nat} (centi : Nat) (pid : BitVec 4) (m d : Nat) (p q : BitVec w → BitVec 8) : Bool :=
  Lanes.check (2 ^ w) (usbArmed (.stimulus [(0, usbSymPads usbJ)]))
    (fun a => usbSched centi pid [p (BitVec.ofNat w a), q (BitVec.ofNat w a)])
    (fun a => usbCycles centi pid [p (BitVec.ofNat w a), q (BitVec.ofNat w a)])
    (usbSegs w centi m d fun a => usbLevels pid [p (BitVec.ofNat w a), q (BitVec.ofNat w a)])
    [Lanes.start w (usbArmed (.stimulus [(0, usbSymPads usbJ)])) [] .stim .idle] (List.range (2 ^ w))
    (fun a _ x => usbHolds pid (p (BitVec.ofNat w a)) (q (BitVec.ofNat w a)) 0x0C x.st)

/-- The receiver gets every packet of a family with the data `p b`, `q b`. -/
theorem usbRecv_of_check {w : Nat} (centi : Nat) (pid : BitVec 4) (m d : Nat) (p q : BitVec w → BitVec 8)
    (h : usbRecvCheck centi pid m d p q = true) (b : BitVec w) :
    usbRxDone (usbRecv centi pid [p b, q b]) pid [p b, q b] = true := by
  obtain ⟨_, -, h⟩ := Lanes.collect_all (N := fun b => usbCycles centi pid [p b, q b])
    (sched := fun b => usbSched centi pid [p b, q b]) (P := fun b _ st _ => usbHolds pid (p b) (q b) 0x0C st)
    (by decide +kernel) h
    (st := fun _ => usbArmed (.stimulus [(0, usbSymPads usbJ)])) (env := fun b => .stimulus (usbSched centi pid [p b, q b]))
    (fun _ => List.foldl_nil) (fun b => by simp [Lanes.Peer.at]) b
  obtain ⟨h1, h2⟩ := usbHolds_sound h
  rw [usbRecv_eq, usbRxDone, h1, h2]
  simp

/-- The receiver gets the packet for every first byte. There is one evaluation for the bytes below
128 and one for the others, so that the kernel needs less memory. -/
theorem usbRecv_all (centi : Nat)
    (h0 : usbRecvCheck centi usbPidData0 48 2 (fun b : BitVec 7 => .cons false b) (fun _ => 0x5A) = true)
    (h1 : usbRecvCheck centi usbPidData0 48 2 (fun b : BitVec 7 => .cons true b) (fun _ => 0x5A) = true) :
    ∀ b : BitVec 8, usbRxDone (usbRecv centi usbPidData0 (usbPayload b)) usbPidData0 (usbPayload b) = true :=
  BitVec.forall_cons_iff.mpr fun x => match x with
    | false => usbRecv_of_check centi usbPidData0 48 2 _ _ h0
    | true => usbRecv_of_check centi usbPidData0 48 2 _ _ h1

/-! ## The transmitter -/

/-- What the transmitter drives in a cycle, as a number: 0 when it lets go of D+, and otherwise one
more than D+ at bit 5 and D- at bit 6. -/
def usbDrive (o : ChipOut) : Nat :=
  match Nat.beq (Nat.land o.uioOe.toNat 32) 0 with
  | true => 0
  | false => Nat.succ (Nat.land o.uioOut.toNat 96)

/-- The symbol that a number of `usbDrive` stands for, and none for 0. -/
def usbDriven : Nat → Option UsbSym
  | 0 => none
  | c + 1 => some ⟨c.testBit 5, c.testBit 6⟩

/-- The number of `usbDrive` says what the transmitter drives: the levels of D+ and D- if it drives
D+, and otherwise nothing. -/
theorem usbDriven_drive (o : ChipOut) : usbDriven (usbDrive o) =
    if o.uioOe.getLsbD usbTxDp then some ⟨o.uioOut.getLsbD usbTxDp, o.uioOut.getLsbD usbTxDm⟩ else none := by
  have h1 : ∀ v : BitVec 8, Nat.beq (Nat.land v.toNat 32) 0 = !v.getLsbD usbTxDp := by decide +kernel
  have h2 : ∀ v : BitVec 8, (Nat.land v.toNat 96).testBit 5 = v.getLsbD usbTxDp ∧
      (Nat.land v.toNat 96).testBit 6 = v.getLsbD usbTxDm := by decide +kernel
  rw [usbDrive, h1]
  cases o.uioOe.getLsbD usbTxDp
  · rfl
  · show some (UsbSym.mk _ _) = some _
    rw [(h2 _).1, (h2 _).2]

/-- Whether two lists of runs are the same. -/
def usbSame : List (Nat × Nat) → List (Nat × Nat) → Bool
  | [], [] => true
  | (j, x) :: r, (k, y) :: s =>
      match Nat.beq j k with
      | false => false
      | true => match Nat.beq x y with
        | false => false
        | true => usbSame r s
  | _, _ => false

/-- If `usbSame` says yes, the two lists are equal. -/
theorem usbSame_eq : ∀ {r s : List (Nat × Nat)}, usbSame r s = true → r = s
  | [], [], _ => rfl
  | (j, x) :: r, (k, y) :: s, h => by
      rw [usbSame] at h
      split at h
      · cases h
      · rename_i h1
        split at h
        · cases h
        · rename_i h2
          rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, usbSame_eq h]
  | [], _ :: _, h => by simp [usbSame] at h
  | _ :: _, [], h => by simp [usbSame] at h

/-- The numbers of `usbDrive` for symbols with D+ at `l`, 16 cycles each. Then comes the end of
packet, both lines low for 32 cycles and J for 16, and then nothing for `k` cycles. -/
def usbBitRuns (k : Nat) : List Bool → List (Nat × Nat)
  | [] => [(32, 1), (16, 65), (k, 0)]
  | true :: l => (16, 33) :: usbBitRuns k l
  | false :: l => (16, 65) :: usbBitRuns k l

/-- `usbTxWave` in runs of equal cycles, for symbols with D+ at `l`. -/
def usbTxRuns (l : List Bool) (n : Nat) : List (Nat × Option UsbSym) :=
  (1, none) :: (20, some usbJ) :: (l.map (fun k => (16, some (usbData k))) ++
    [(32, some usbSE0), (16, some usbJ), (n - (69 + 16 * l.length), none)])

/-- `usbTxRuns` are the runs of `usbTxWave`. -/
theorem usbTxWave_eq (l : List Bool) (n : Nat) : usbTxWave (l.map usbData) n = Lanes.expand (usbTxRuns l n) := by
  have h : ∀ l : List Bool, (l.map usbData).flatMap (fun s => List.replicate usbBitCycles (some s)) =
      Lanes.expand (l.map fun k => (16, some (usbData k))) := by
    intro l
    induction l with
    | nil => rfl
    | cons k l ih => rw [List.map_cons, List.flatMap_cons, ih]; rfl
  have hc : ∀ l : List Bool, (Lanes.expand (l.map fun k => (16, some (usbData k)))).length = 16 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons k l ih => rw [List.map_cons, Lanes.expand_cons, List.length_append, ih, List.length_replicate, List.length_cons]; omega
  simp only [usbTxWave, h, usbTxRuns, Lanes.expand_cons, Lanes.expand_append, Lanes.expand_nil, List.append_nil]
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil, hc]
  rw [show usbTxDiv * (1 + usbTxExecPerBit) = 20 from by decide, show usbBitCycles = 16 from by decide,
    show 0 + 1 + 20 + 16 * l.length + 2 * 16 + 16 = 69 + 16 * l.length by omega]
  simp only [List.append_assoc]
  rfl

/-- `usbTxRuns` is what these numbers of `usbDrive` stand for: one cycle of nothing, 20 of J, and
then `usbBitRuns`. -/
theorem usbTxRuns_eq (l : List Bool) (n : Nat) : usbTxRuns l n =
    Lanes.mapRuns usbDriven ((1, 0) :: (20, 65) :: usbBitRuns (n - (69 + 16 * l.length)) l) := by
  have h : ∀ (k : Nat) (l : List Bool), l.map (fun k => (16, some (usbData k))) ++ [(32, some usbSE0), (16, some usbJ), (k, none)] =
      Lanes.mapRuns usbDriven (usbBitRuns k l) := by
    intro k l
    induction l with
    | nil => rfl
    | cons b l ih => cases b <;> exact congrArg _ ih
  rw [usbTxRuns, h]
  rfl

/-- The chip with its bus wired back to its own inputs, at rest, when the host queues a packet. -/
def usbRest : ChipState := (runCollect (usbArmed usbBus) usbBus 40).2.1

/-- The words of `usbDataTxWords`, made with the recursive encoder. -/
def usbTxWords (pid : BitVec 4) (payload : List (BitVec 8)) : List Word :=
  usbTxCodeWords ((usbLevels pid payload).map usbData)

/-- The threads of `usbSend` for all payloads `p b`, `q b` that take four words, when the
transmitter is switched on. -/
def usbSenders {w : Nat} (pid : BitVec 4) (p q : BitVec w → BitVec 8) : List Lanes.Thread :=
  (((Lanes.queued usbRest 0 (fun b => usbTxWords pid [p b, q b]) 4).act
      (some (.exec 0 (Reg.instrWord (.jmp .always 4))))).step (Lanes.ones (2 ^ w)) usbRest (Lanes.program usbRest)
    (Lanes.lanesWhere fun b => (usbTxWords pid [p b, q b]).length == 4) 0 none).map
    fun x => ⟨x.1, x.2, .pulled [(usbTxDp, usbRxDp), (usbTxDm, usbRxDm)] [usbTxDp], .idle⟩

/-- The chip of `usbSend` when the transmitter is switched on. -/
def usbStart (pid : BitVec 4) (payload : List (BitVec 8)) : ChipState :=
  enable ((((usbTxWords pid payload).foldl (fun st w => push st usbTxSm w) usbRest).hostWrite (Reg.smInstr usbTxSm)
    (Reg.instrWord (.jmp .always 4))).step 0 none).1 7

/-- `usbSend` is one run that starts from `usbStart`. -/
theorem usbSend_eq (pid : BitVec 4) (payload : List (BitVec 8)) (n : Nat) : usbSend pid payload n =
    ((runCollect (usbStart pid payload) usbBus n).1, (runCollect (usbStart pid payload) usbBus n).2.1) := by
  rw [usbStart, usbTxWords, ← usbDataSymbols_eq]; rfl

/-- Every thread of `usbSenders` is in the state `usbStart` in each of its lanes. -/
theorem usbSenders_at {w : Nat} (pid : BitVec 4) (p q : BitVec w → BitVec 8) (h3 : usbRest.sms.size = numSM)
    (sched : Nat → List (Nat × BitVec 20)) (b : BitVec w) {t : Lanes.Thread} (ht : t ∈ usbSenders pid p q)
    (hl : Lanes.flag t.lanes b.toNat = true) :
    t.at (enable usbRest 7) sched b.toNat = ⟨usbStart pid [p b, q b], usbBus, .idle⟩ := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
  obtain ⟨h1, h2⟩ := Lanes.Chip.step_at b.isLt usbRest hx hl
  rw [Lanes.flag_lanesWhere] at h1
  have hq := Lanes.queued_at h3 0 (fun b => usbTxWords pid [p b, q b]) b
  rw [eq_of_beq h1] at hq
  rw [Lanes.Chip.act_at, hq, Lanes.get_zero] at h2
  have h2 : x.2.at usbRest b.toNat = ((((usbTxWords pid [p b, q b]).foldl (fun st w => push st usbTxSm w) usbRest).hostWrite
    (Reg.smInstr usbTxSm) (Reg.instrWord (.jmp .always 4))).step 0 none).1 := h2
  have he : ∀ {st : ChipState}, st.sms.size = numSM → enable st 7 = { st with enabled := 7 } := fun h => Lanes.enable_eq h (7 : Fin 16)
  rw [usbStart, ← h2, he h3, he rfl]
  rfl

/-- One evaluation of `usbSend` for every `b`, with the payload `p b`, `q b`: whether the lines show
the packet and the decoder has it at the end, in every lane. -/
def usbSendCheck {w : Nat} (pid : BitVec 4) (p q : BitVec w → BitVec 8) (n : Nat) : Bool :=
  Lanes.check (2 ^ w) (enable usbRest 7) (fun _ => []) (fun _ => n) (Lanes.still w n) (usbSenders pid p q)
    (List.range (2 ^ w)) (fun a r x =>
      usbSame (Lanes.squash (Lanes.mapRuns (fun x => usbDrive x.1) r)) (Lanes.squash ((1, 0) :: (20, 65) ::
        usbBitRuns (n - (69 + 16 * (usbLevels pid [p (BitVec.ofNat w a), q (BitVec.ofNat w a)]).length))
          (usbLevels pid [p (BitVec.ofNat w a), q (BitVec.ofNat w a)]))) &&
      usbHolds pid (p (BitVec.ofNat w a)) (q (BitVec.ofNat w a)) 0x0D x.st)

/-- If `usbSendCheck` passes, then for every `b` the lines show the packet, the host reads its bytes
back, and the interrupt flags are 0x0D. -/
theorem usbSend_of_check {w : Nat} (pid : BitVec 4) (p q : BitVec w → BitVec 8) (n : Nat)
    (h : usbSendCheck pid p q n = true) (b : BitVec w) :
    usbBusTrace (usbSend pid [p b, q b] n).1 = usbTxWave (usbDataSymbols pid [p b, q b]) n ∧
      usbHostCollect (usbSend pid [p b, q b] n).2 = usbPacketBytes pid [p b, q b] ∧
      (usbSend pid [p b, q b] n).2.shared.irq = 0x0D := by
  have h3 : usbRest.sms.size = numSM := by decide +kernel
  obtain ⟨r, h1, h2⟩ := Lanes.check_sound h b.isLt (List.mem_range.mpr b.isLt)
    (w := ⟨usbStart pid [p b, q b], usbBus, .idle⟩) (fun t ht hl => usbSenders_at pid p q h3 _ b ht hl)
  have hb : BitVec.ofNat w b.toNat = b := by simp
  simp only [hb, Bool.and_eq_true] at h2
  rw [usbSend_eq, Lanes.runCollect_eq]
  refine ⟨?_, usbHolds_sound h2.2⟩
  rw [usbDataSymbols_eq, usbTxWave_eq, usbTxRuns_eq, ← Lanes.map_expand, ← Lanes.expand_congr (usbSame_eq h2.1),
    ← Lanes.map_expand, ← h1, usbBusTrace, List.map_map, List.map_map]
  exact List.map_congr_left fun x _ => (usbDriven_drive x.1).symm

/-- `usbSend_of_check` for every first byte, in four evaluations by its two highest bits, so that
the kernel needs less memory. -/
theorem usbSend_all : ∀ b : BitVec 8,
    usbBusTrace (usbSend usbPidData0 (usbPayload b) 1200).1 = usbTxWave (usbSyms b) 1200 ∧
      usbHostCollect (usbSend usbPidData0 (usbPayload b) 1200).2 = usbPacketBytes usbPidData0 (usbPayload b) ∧
      (usbSend usbPidData0 (usbPayload b) 1200).2.shared.irq = 0x0D :=
  BitVec.forall_cons_iff.mpr fun x => BitVec.forall_cons_iff.mpr fun y => match x, y with
    | false, false => usbSend_of_check usbPidData0 (fun b => .cons false (.cons false b)) (fun _ => 0x5A) 1200 (by decide +kernel)
    | false, true => usbSend_of_check usbPidData0 (fun b => .cons false (.cons true b)) (fun _ => 0x5A) 1200 (by decide +kernel)
    | true, false => usbSend_of_check usbPidData0 (fun b => .cons true (.cons false b)) (fun _ => 0x5A) 1200 (by decide +kernel)
    | true, true => usbSend_of_check usbPidData0 (fun b => .cons true (.cons true b)) (fun _ => 0x5A) 1200 (by decide +kernel)

/-! ## The theorems -/

/-- **The transmitter drives the two wires exactly as the encoder asks, cycle by cycle**, over 1200
cycles and for every first data byte. -/
theorem usb_tx_bus :
    ∀ b : BitVec 8, usbBusTrace (usbSend usbPidData0 (usbPayload b) 1200).1 = usbTxWave (usbSyms b) 1200 :=
  fun b => (usbSend_all b).1

/-- **Through the loopback the host reads the bytes of the packet**, and the flags are the
transmitter's end of packet and the receiver's start and end, for every first data byte. -/
theorem usb_loopback :
    ∀ b : BitVec 8,
      let st := (usbSend usbPidData0 (usbPayload b) 1200).2
      usbHostCollect st = usbPacketBytes usbPidData0 (usbPayload b) ∧ st.shared.irq = 0x0D :=
  fun b => (usbSend_all b).2

/-- **The receiver gets the packet at the normal bit time of 16 cycles**, for every first data byte. -/
theorem usb_rx_nominal : ∀ b : BitVec 8, usbRxDone (usbRecv 1600 usbPidData0 (usbPayload b)) usbPidData0 (usbPayload b) :=
  usbRecv_all 1600 (by decide +kernel) (by decide +kernel)

/-- **The receiver gets the packet from a sender that is 1.5 % too fast**, with a bit time of 15.76
cycles, for every first data byte. -/
theorem usb_rx_fast : ∀ b : BitVec 8, usbRxDone (usbRecv 1576 usbPidData0 (usbPayload b)) usbPidData0 (usbPayload b) :=
  usbRecv_all 1576 (by decide +kernel) (by decide +kernel)

/-- **The receiver gets the packet from a sender that is 1.5 % too slow**, with a bit time of 16.24
cycles, for every first data byte. -/
theorem usb_rx_slow : ∀ b : BitVec 8, usbRxDone (usbRecv 1624 usbPidData0 (usbPayload b)) usbPidData0 (usbPayload b) :=
  usbRecv_all 1624 (by decide +kernel) (by decide +kernel)

/-- **The receiver gets the packet from a sender that is 3.1 % too fast**, with a bit time of 15.5
cycles, for every first data byte. -/
theorem usb_rx_margin_fast : ∀ b : BitVec 8, usbRxDone (usbRecv 1550 usbPidData0 (usbPayload b)) usbPidData0 (usbPayload b) :=
  usbRecv_all 1550 (by decide +kernel) (by decide +kernel)

/-- **The receiver gets the packet from a sender that is 3.1 % too slow**, with a bit time of 16.5
cycles, for every first data byte. -/
theorem usb_rx_margin_slow : ∀ b : BitVec 8, usbRxDone (usbRecv 1650 usbPidData0 (usbPayload b)) usbPidData0 (usbPayload b) :=
  usbRecv_all 1650 (by decide +kernel) (by decide +kernel)

/-- A DATA1 packet with the data `FF FF`, which needs five stuffed bits, comes through. -/
theorem usb_rx_stuffing : usbRxDone (usbRecv 1600 usbPidData1 [0xFF, 0xFF]) usbPidData1 [0xFF, 0xFF] :=
  usbRecv_of_check (w := 0) 1600 usbPidData1 53 0 (fun _ => 0xFF) (fun _ => 0xFF) (by decide +kernel) 0

end Corollary.Proofs
