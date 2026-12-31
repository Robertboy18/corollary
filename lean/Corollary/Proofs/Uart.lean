import Corollary.Lanes.Trace
import Corollary.Scenarios.Uart

/-!
# Sending and receiving a UART byte

8N1 idles high. Send a low start bit, eight data bits (least significant first) and a high stop bit.
There’s no clock wire, so both ends have to agree on the bit duration.

`uartTxTrace` is what our transmitter, on machine 0 with divider `d`, puts on the TX pin for a byte.
`uartTxExpected` is what it should: high for `8d + 1` cycles, a correct frame with `8d` cycles per
bit, then high again. The frame is written out bit by bit (`frameLevels`). That the two are the same
is `uart_tx_frame` in `Corollary.Proofs.UartStream`.

`uart_rx_decodes_nominal`: for every byte, if you give the receiver on machine 1 a frame at the
normal rate, exactly that byte arrives in the RX FIFO. `uart_rx_decodes_fast` and
`uart_rx_decodes_slow` say the same for a sender that is one cycle per bit too fast or too slow,
because no real sender is exactly on time. These are at divider 3. `uart_rx_decodes_div1` is the
normal rate at divider 1.

`uart_full_duplex`: both programs at once, the transmitter at address 0 and the receiver moved up
right behind it, with a frame arriving on RX while the transmitter is three bits into its own. For
every byte that is sent, the TX pin looks exactly as if the transmitter were alone, and the arriving
byte is received. The arriving byte is the sent byte rotated left by one bit, so every byte is sent
and every byte is received, but not every pair is run.
-/

namespace Corollary.Proofs

open Programs

-- the kernel evaluates the runs, and the elaborator must not try to
attribute [local irreducible] runCollect ChipState.step ChipState.hostWrite
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- one evaluation at a time, so that their memory does not add up
set_option Elab.async false

/-- The frame of `b` as levels on the pin, `p` cycles per bit: the start bit, the eight data bits,
lowest first, the stop bit. -/
def frameLevels (p : Nat) (b : BitVec 8) : List Bool :=
  List.replicate p false ++
    (List.range 8).flatMap (fun i => List.replicate p (b.getLsbD i)) ++
    List.replicate p true

/-- The chip with the transmitter loaded and switched on, and `b` waiting in its TX FIFO. -/
def uartTxStart (d : Nat) (b : BitVec 8) : ChipState :=
  push (enable (loaded uartTxSm (uartTx d)) (1 <<< uartTxSm)) uartTxSm (b.setWidth 32)

/-- The levels on the TX pin for `8d + 1 + 80d + m` cycles. -/
def uartTxTrace (d : Nat) (b : BitVec 8) (m : Nat) : List Bool :=
  pinTrace (runCollect (uartTxStart d b) (constEnv (BitVec.allOnes 20)) (8 * d + 1 + 80 * d + m)).1
    uartTxPin

/-- What the levels on TX have to be: idle, the frame, idle. -/
def uartTxExpected (d : Nat) (b : BitVec 8) (m : Nat) : List Bool :=
  List.replicate (8 * d + 1) true ++ frameLevels (8 * d) b ++ List.replicate m true

/-- `uartTxExpected` in runs of equal levels. -/
def uartTxRuns (d : Nat) (b : BitVec 8) (m : Nat) : List (Nat × Bool) :=
  [(8 * d + 1, true), (8 * d, false)] ++ (List.range 8).map (fun i => (8 * d, b.getLsbD i)) ++
    [(8 * d, true), (m, true)]

/-- `uartTxRuns` and `uartTxExpected` are the same levels. -/
theorem uartTxExpected_eq (d : Nat) (b : BitVec 8) (m : Nat) :
    uartTxExpected d b m = Lanes.expand (uartTxRuns d b m) := by
  simp [uartTxExpected, frameLevels, uartTxRuns, Lanes.expand, List.flatMap_map]

/-! ## Receiver -/

/-- The chip with the receiver loaded on machine 1 and switched on. -/
def uartRxStart (d : Nat) : ChipState := enable (loaded uartRxSm (uartRx d)) (1 <<< uartRxSm)

/-- What is in the RX FIFO after one frame with `b` at `p` cycles per bit. The frame starts at cycle
4 and the run lasts `4 + 12 * p` cycles. -/
def uartRxResult (d p : Nat) (b : BitVec 8) : List Word :=
  let env : Env := .stimulus (uartFrame 4 p b)
  ((runCollect (uartRxStart d) env (4 + 12 * p)).2.1.sm uartRxSm).rx.data

/-- The received byte is in the top byte of the word. -/
def rxWord (b : BitVec 8) : Word := b.setWidth 32 <<< 24

/-- If one evaluation over all bytes finds the right words, then every byte is received. -/
theorem uartRxResult_of_check {d p : Nat} (hs : (uartRxStart d).sms.size = numSM)
    (h : Lanes.check (2 ^ 8) (uartRxStart d) (fun a => uartFrame 4 p (BitVec.ofNat 8 a)) (fun _ => 4 + 12 * p)
      (Lanes.segments (2 ^ 8) (fun _ => 4 + 12 * p) fun a => uartFrame 4 p (BitVec.ofNat 8 a))
      [Lanes.start 8 (uartRxStart d) [] .stim .idle] (List.range (2 ^ 8))
      (fun a _ x => (x.st.sm uartRxSm).rx.data == [rxWord (BitVec.ofNat 8 a)]) = true) (b : BitVec 8) :
    uartRxResult d p b = [rxWord b] := by
  obtain ⟨_, -, h⟩ := Lanes.collect_all (w := 8) (N := fun _ => 4 + 12 * p)
    (P := fun b _ st _ => (st.sm uartRxSm).rx.data == [rxWord b]) (sched := fun b => uartFrame 4 p b) hs h (st := fun _ => uartRxStart d)
    (env := fun b => .stimulus (uartFrame 4 p b)) (fun _ => List.foldl_nil) (fun b => by simp [Lanes.Peer.at]) b
  exact eq_of_beq h

/-- **Every byte is received at the normal rate.** -/
theorem uart_rx_decodes_nominal : ∀ b : BitVec 8, uartRxResult 3 24 b = [rxWord b] :=
  uartRxResult_of_check (by decide +kernel) (by decide +kernel)

/-- A sender that is one cycle per bit too fast (4 % here) is still received. -/
theorem uart_rx_decodes_fast : ∀ b : BitVec 8, uartRxResult 3 23 b = [rxWord b] :=
  uartRxResult_of_check (by decide +kernel) (by decide +kernel)

/-- A sender that is one cycle per bit too slow is still received. -/
theorem uart_rx_decodes_slow : ∀ b : BitVec 8, uartRxResult 3 25 b = [rxWord b] :=
  uartRxResult_of_check (by decide +kernel) (by decide +kernel)

/-- At divider 1, the setting of the firmware that `corollary emit` writes, every byte is received
at the normal rate of 8 cycles per bit. The theorem says nothing about another rate. A whole cycle
per bit is too much to be off here: if we evaluate `uartRxResult 1 7` and `uartRxResult 1 9` for the
256 bytes, only 4 and 8 of them are right. -/
theorem uart_rx_decodes_div1 : ∀ b : BitVec 8, uartRxResult 1 8 b = [rxWord b] :=
  uartRxResult_of_check (by decide +kernel) (by decide +kernel)

/-- What happens to a frame without a stop bit: the RX FIFO and the interrupt flags. -/
def uartRxBadStop (b : BitVec 8) : List Word × BitVec 8 :=
  let env : Env := .stimulus (uartFrame 4 24 b (stopOk := false) ++ [(4 + 11 * 24, BitVec.allOnes 20)])
  let st := (runCollect (uartRxStart 3) env (4 + 14 * 24)).2.1
  ((st.sm uartRxSm).rx.data, st.shared.irq)

/-- **A frame without its stop bit is not received**, and the receiver raises interrupt 5 (4 plus
the number of its machine). -/
theorem uart_rx_rejects_bad_stop : ∀ b : BitVec 8, uartRxBadStop b = ([], 0x20) := fun b => by
  obtain ⟨_, -, h⟩ := Lanes.collect_all (w := 8) (N := fun _ => 4 + 14 * 24) (F := uartRxStart 3) (ws := []) (p := .stim)
    (sched := fun b => uartFrame 4 24 b (stopOk := false) ++ [(4 + 11 * 24, BitVec.allOnes 20)])
    (segs := Lanes.segments (2 ^ 8) (fun _ => 4 + 14 * 24) fun a =>
      uartFrame 4 24 (BitVec.ofNat 8 a) (stopOk := false) ++ [(4 + 11 * 24, BitVec.allOnes 20)])
    (P := fun _ _ st _ => (st.sm uartRxSm).rx.data == [] && st.shared.irq == 0x20)
    (st := fun _ => uartRxStart 3)
    (env := fun b => .stimulus (uartFrame 4 24 b (stopOk := false) ++ [(4 + 11 * 24, BitVec.allOnes 20)]))
    (by decide +kernel) (by decide +kernel) (fun _ => List.foldl_nil) (fun b => by simp [Lanes.Peer.at]) b
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  simp only [uartRxBadStop, h.1, h.2]

/-! ## Full duplex -/

/-- The transmitter on machine 0 at address 0 and the receiver on machine 1 right above it, both at
divider `d` and switched on, with `b` in the transmitter's FIFO. -/
def uartDuplexStart (d : Nat) (b : BitVec 8) : ChipState :=
  let st := loadedAll [(uartTxSm, uartTx d), (uartRxSm, (uartRx d).at uartTxProgram.lines.length)]
  enable (push st uartTxSm (b.setWidth 32)) ((1 <<< uartTxSm) ||| (1 <<< uartRxSm))

/-- The cycle in which the arriving frame starts: three bits into the one that is sent. -/
def uartDuplexOffset (d : Nat) : Nat := 8 * d + 1 + 3 * 8 * d

/-- The levels on the TX pin and the receiver's FIFO when `c` arrives while `b` is sent, with `8d`
cycles per bit in both directions. The run ends `m` cycles after the frame that is sent. -/
def uartDuplexRun (d : Nat) (b c : BitVec 8) (m : Nat) : List Bool × List Word :=
  let env : Env := .stimulus (uartFrame (uartDuplexOffset d) (8 * d) c)
  let (outs, st, _) := runCollect (uartDuplexStart d b) env (8 * d + 1 + 80 * d + m)
  (pinTrace outs uartTxPin, (st.sm uartRxSm).rx.data)

/-- **Sending and receiving at the same time don't disturb each other**, at divider 3 and for every
byte that is sent: the frame on TX is exact and the arriving byte is received. -/
theorem uart_full_duplex :
    ∀ b : BitVec 8, uartDuplexRun 3 b (b.rotateLeft 1) 120 = (uartTxExpected 3 b 120, [rxWord (b.rotateLeft 1)]) :=
  fun b => by
  obtain ⟨r, h1, h2⟩ := Lanes.collect_all (w := 8) (N := fun _ => 8 * 3 + 1 + 80 * 3 + 120)
    (F := enable (loadedAll [(uartTxSm, uartTx 3), (uartRxSm, (uartRx 3).at uartTxProgram.lines.length)])
      ((1 <<< uartTxSm) ||| (1 <<< uartRxSm)))
    (ws := [(0, fun b => b.setWidth 32)]) (p := .stim)
    (sched := fun b => uartFrame (uartDuplexOffset 3) (8 * 3) (b.rotateLeft 1))
    (segs := Lanes.segments (2 ^ 8) (fun _ => 8 * 3 + 1 + 80 * 3 + 120) fun a =>
      uartFrame (uartDuplexOffset 3) (8 * 3) ((BitVec.ofNat 8 a).rotateLeft 1))
    (P := fun b r st _ => (Lanes.squash (Lanes.mapRuns (fun x => Lanes.pinOf uartTxPin x.1) r) ==
        Lanes.squash (uartTxRuns 3 b 120)) && (st.sm uartRxSm).rx.data == [rxWord (b.rotateLeft 1)])
    (st := uartDuplexStart 3) (env := fun b => .stimulus (uartFrame (uartDuplexOffset 3) (8 * 3) (b.rotateLeft 1)))
    (by decide +kernel) (by decide +kernel)
    (fun _ => (Lanes.enable_push (by decide +kernel) 0 _ 3).symm) (fun b => by simp [Lanes.Peer.at]) b
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  simp only [uartDuplexRun, h1, h2.2, Lanes.pinTrace_expand, Lanes.expand_congr h2.1, uartTxExpected_eq]

end Corollary.Proofs
