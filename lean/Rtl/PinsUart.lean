import Rtl.Boot
import Corollary.Proofs.Drives

/-!
# UART from reset to the pins

These are theorems about the Verilog with the UART programs on it. After a reset the host uses the
SPI port to load the transmitter on machine 0 and queue one byte, or to load the receiver on machine
1. Then it switches the machine on and leaves the port alone.

* `pins_uart_tx`: the level and the output enable of TX, `uio[1]`, on every clock from reset to the
  end of the run (`pinDrive`), with nothing connected to the other pins.
* `pins_uart_rx`: a frame arrives on RX, `uio[2]`, which is high before it. What we look at is the
  RX FIFO inside the chip at the end, not a host read.

Both are about the images that `corollary emit` writes, at divider 1 and so 8 clocks per bit (3.125
Mbaud at 25 MHz). The `_div3` theorems have 24 clocks per bit.
-/

namespace Rtl.Chip
open Corollary Corollary.Proofs Corollary.Programs

-- the kernel evaluates the runs, and the elaborator must not try to
attribute [local irreducible] runCollect ChipState.step ChipState.hostWrite
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- one evaluation at a time, so that their memory does not add up
set_option Elab.async false

/-! ## Transmitter -/

/-- The writes of a host that sends the byte `b` over UART, at divider `d`. -/
def uartTxW (d : Nat) (b : BitVec 8) : List (BitVec 7 × Word) := bootW uartTxSm (uartTx d) [b.setWidth 32]

/-- What the transmitter drives on TX for every byte, from one evaluation over all of them. -/
theorem uart_tx_drives_of_check {d m : Nat} (hs : (enable (loaded uartTxSm (uartTx d)) (1 <<< uartTxSm)).sms.size = numSM)
    (h : Lanes.check (2 ^ 8) (enable (loaded uartTxSm (uartTx d)) (1 <<< uartTxSm)) (fun _ => [(0, BitVec.allOnes 20)])
      (fun _ => 8 * d + 1 + 80 * d + m) (Lanes.still 8 (8 * d + 1 + 80 * d + m))
      [Lanes.start 8 (enable (loaded uartTxSm (uartTx d)) (1 <<< uartTxSm)) [(0, fun b => b.setWidth 32)] .stim .idle]
      (List.range (2 ^ 8)) (fun a r _ => Lanes.squash (Lanes.mapRuns (fun x => pinDrive uartTxPin x.1) r) ==
        Lanes.squash (Lanes.mapRuns some (uartTxRuns d (BitVec.ofNat 8 a) m))) = true) (b : BitVec 8) :
    (runCollect (uartTxStart d b) UartTx.idleEnv (8 * d + 1 + 80 * d + m)).1.map (pinDrive uartTxPin) = (uartTxExpected d b m).map some := by
  obtain ⟨r, h1, h2⟩ := Lanes.collect_all (w := 8) (N := fun _ => 8 * d + 1 + 80 * d + m) (sched := fun _ => [(0, BitVec.allOnes 20)])
    (P := fun b r _ _ => Lanes.squash (Lanes.mapRuns (fun x => pinDrive uartTxPin x.1) r) ==
      Lanes.squash (Lanes.mapRuns some (uartTxRuns d b m)))
    hs h (st := uartTxStart d) (env := fun _ => UartTx.idleEnv) (fun _ => rfl) (fun _ => rfl) b
  rw [h1, List.map_map, uartTxExpected_eq, Lanes.map_expand, Lanes.map_expand]
  exact Lanes.expand_congr (eq_of_beq h2)

/-- If the model sends every byte as it should (`h`), so does the Verilog in the session `uartTxW`.
`l` is what TX shows before that, while the program is loaded. -/
theorem uart_tx_run {d n m : Nat} (hn : 3 + n = 8 * d + 1 + 80 * d + m) (hb : Boots (loadW uartTxSm (uartTx d)) (loaded uartTxSm (uartTx d)))
    {l : List (Nat × Option Bool)}
    (ho : Lanes.squash (Lanes.mapRuns (pinDrive uartTxPin) (bootRuns (loadW uartTxSm (uartTx d)) ++ [(326 * 1 + 323, (loaded uartTxSm (uartTx d)).outputs)])) =
      Lanes.squash l) (hm : ∀ b, blindTwice (uartTxStart d b) = true)
    (h : ∀ b, (runCollect (uartTxStart d b) UartTx.idleEnv (8 * d + 1 + 80 * d + m)).1.map (pinDrive uartTxPin) = (uartTxExpected d b m).map some)
    (b : BitVec 8) :
    (onPins (uartTxW d b) n UartTx.idleEnv).1.map (pinDrive uartTxPin) = Lanes.expand l ++ (uartTxExpected d b m).map some := by
  have key := onPins_stim hb (sm := uartTxSm) (by decide) [b.setWidth 32] (1 <<< uartTxSm) n (s := [(0, BitVec.allOnes 20)])
    (s' := [(0, BitVec.allOnes 20)]) (S := uartTxStart d b) (by simp [highUntil]) (by simp) (ready_eq 0 1 _ (atRest_iff.mp hb.rest).1)
    (settles_blind (hm b) _ _ _)
  simp only [List.length_singleton] at key
  rw [uartTxW, bootW, txW, List.map_nil, UartTx.idleEnv, constEnv, key.1, List.map_append, hn, outsBefore_map _ ho, ← h b]
  rfl

/-- **One byte at the pins, with the emitted image**, at divider 1. TX is high impedance for 3,258
clocks from reset, until the load has switched its driver on. From then on the chip drives it in
every clock. It's high for 977 clocks, and then comes `uartTxExpected 1 b 34`: high for 9 clocks,
the 8N1 frame of `b` at 8 clocks per bit, and high for 34 clocks. So a line with a pull-up is high
from reset to the start bit at clock 4,244. -/
theorem pins_uart_tx (b : BitVec 8) : (onPins (uartTxW 1 b) 120 UartTx.idleEnv).1.map (pinDrive uartTxPin) =
    List.replicate 3258 none ++ List.replicate 977 (some true) ++ (uartTxExpected 1 b 34).map some := by
  have h := uart_tx_run (d := 1) (n := 120) (m := 34) (l := [(3258, none), (977, some true)]) (by decide)
    ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
    (uart_tx_drives_of_check (by decide +kernel) (by decide +kernel)) b
  simpa only [Lanes.expand_cons, Lanes.expand_nil, List.append_nil] using h

/-- **One byte at the pins at divider 3**, with 24 clocks per bit. The load and the clocks after it
are as in `pins_uart_tx`, high impedance for 3,258 clocks and high for 977. -/
theorem pins_uart_tx_div3 (b : BitVec 8) : (onPins (uartTxW 3 b) 300 UartTx.idleEnv).1.map (pinDrive uartTxPin) =
    List.replicate 3258 none ++ List.replicate 977 (some true) ++ (uartTxExpected 3 b 38).map some := by
  have h := uart_tx_run (d := 3) (n := 300) (m := 38) (l := [(3258, none), (977, some true)]) (by decide)
    ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
    (uart_tx_drives_of_check (by decide +kernel) (by decide +kernel)) b
  simpa only [Lanes.expand_cons, Lanes.expand_nil, List.append_nil] using h

/-! ## Receiver -/

/-- The writes of a host that loads the UART receiver at divider `d` and starts it. -/
def uartRxW (d : Nat) : List (BitVec 7 × Word) := bootW uartRxSm (uartRx d) []

/-- If the model receives every byte (`h`), so does the Verilog in the session `uartRxW` at its
pins. The other hypotheses are about the load and the frame, and evaluation settles them. -/
theorem uart_rx_run {d p : Nat} (hb : Boots (loadW uartRxSm (uartRx d)) (loaded uartRxSm (uartRx d)))
    (hm : meets (withSync (UartTx.idlePads (loaded uartRxSm (uartRx d)).outputs) (UartTx.idlePads (loaded uartRxSm (uartRx d)).outputs)
      (uartRxStart d)) (uartRxStart d) = true)
    (hs : ∀ b : BitVec 8, highUntil (onClock (loadW uartRxSm (uartRx d)) 0) (uartFrame (onClock (loadW uartRxSm (uartRx d)) 0 + 4) p b) = true ∧
      (uartFrame (onClock (loadW uartRxSm (uartRx d)) 0 + 4) p b).map (fun x => (x.1 - onClock (loadW uartRxSm (uartRx d)) 0, x.2)) =
        uartFrame 4 p b ∧ highUntil 2 (uartFrame 4 p b) = true)
    (h : ∀ b, uartRxResult d p b = [rxWord b]) (b : BitVec 8) :
    rxOfR (onPins (uartRxW d) (1 + 12 * p) (.stimulus (uartFrame (onClock (loadW uartRxSm (uartRx d)) 0 + 4) p b))).2.1.chip uartRxSm =
      [rxWord b] := by
  have e := (onPins_stim hb (sm := uartRxSm) (by decide) [] (1 <<< uartRxSm) (1 + 12 * p) (S := uartRxStart d) (hs b).1 (hs b).2.1 rfl
    (settles_stim hm (hs b).2.2)).2.1 uartRxSm
  rw [show 3 + (1 + 12 * p) = 4 + 12 * p by omega] at e
  exact e.trans (h b)

/-- **One frame at the pins, with the emitted image**, at divider 1. An 8N1 frame of `b` at 8 clocks
per bit that begins four clocks after the machine is switched on leaves one word in the RX FIFO,
with `b` in its top byte. -/
theorem pins_uart_rx (b : BitVec 8) :
    rxOfR (onPins (uartRxW 1) (1 + 12 * 8) (.stimulus (uartFrame (onClock (loadW uartRxSm (uartRx 1)) 0 + 4) 8 b))).2.1.chip uartRxSm =
      [rxWord b] :=
  uart_rx_run ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) uart_rx_decodes_div1 b

/-- **One frame at the pins at divider 3**, with 24 clocks per bit. It leaves one word in the RX
FIFO, with `b` in its top byte. -/
theorem pins_uart_rx_div3 (b : BitVec 8) :
    rxOfR (onPins (uartRxW 3) (1 + 12 * 24) (.stimulus (uartFrame (onClock (loadW uartRxSm (uartRx 3)) 0 + 4) 24 b))).2.1.chip uartRxSm =
      [rxWord b] :=
  uart_rx_run ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) uart_rx_decodes_nominal b

end Rtl.Chip
