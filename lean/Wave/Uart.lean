import Wave.Listen
import Wave.Text
import Corollary.Programs.Uart

/-!
# Checking the UART against its drawings

The two UART programs of the library, each against a picture of a frame. All of this is at clock
divider 1, which means 8 clocks per bit.

* `uart_tx_drawn`: from reset, at the RTL pins, the transmitter sends every 32-bit word
  as drawn: start bit, bits 0 to 7, stop bit. One evaluation in 33 lanes covers the 2^32 words.
* `uart_rx_drawn`: the receiver gets every byte right for every waveform on RX that is low in the
  first clock of the start bit, has the right level in one clock of each data bit and is high from
  the middle of the stop bit on. The frame may come at any time, and in the other 67 clocks of the
  frame the line may do anything, on every clock anew. One evaluation in 76 lanes covers 2^75
  waveforms, and every length of the idle time.
* `uart_rx_stream`: any number of such bytes, at the full rate or with pauses of any length, and the
  host reads them while the next ones come in.
-/

namespace Wave.Uart

open Corollary Corollary.Lanes Corollary.Proofs Corollary.Programs Rtl.Chip

set_option maxRecDepth 100000

/-- The frame of the transmitter, 8 clocks per cell and 1 more for the first. -/
def txFrame : Drawing := .ofText 8 1 [(.drives, uartTxPin, "-_abcdefgh---")]

/-- The transmitter passes the check of its drawing. -/
theorem tx_check : txFrame.check 32 (switched (loaded uartTxSm (uartTx 1)) 1) [(0, .ofText "543210zyxwvutsrqponmlkjihgfedcba")] [] = true := by
  decide +kernel

/-- The host's writes load the transmitter. -/
theorem tx_loads : Boots (loadW uartTxSm (uartTx 1)) (loaded uartTxSm (uartTx 1)) := ⟨by decide +kernel, by decide +kernel⟩

/-- **Every word at once.** From reset, over the SPI pins: load the transmitter, queue the word
whose bits are `β`, switch the machine on. From that clock on TX is as drawn. -/
theorem uart_tx_drawn (β : Nat → Bool) :
    let r := onPins (sessionW (loadW uartTxSm (uartTx 1)) 0 [wordOf β 32 (.ofText "543210zyxwvutsrqponmlkjihgfedcba")] 1 []) (txFrame.clocks (fun _ => 0) - 3)
      (.stimulus [])
    txFrame.Shows (fun _ => 0) β fun t => outIn r.1 (onClock (loadW uartTxSm (uartTx 1)) 1 + t) := by
  refine (Drawing.on_pins (sm := 0) (mask := 1) (fs := [_]) tx_loads (by decide +kernel) tx_check (fun _ => 0) β (by decide +kernel) ?_).1
  intro c t _
  refine ⟨fun l hl hs => ?_, fun p hp _ => ?_⟩
  · obtain rfl := List.mem_singleton.mp hl
    exact absurd hs (by decide)
  · exact (by decide : ∀ p, p < 20 → (BitVec.allOnes 20).getLsbD p = true) p hp

/-- The frame at the receiver, one clock per cell. The first cell has 2 more, and a break. -/
def rxFrame : Drawing := .ofText 1 2 [(.hears, uartRxPin,
  "-:_???????????a???????b???????c???????d???????e???????f???????g???????h???????----------")]

/-- The receiver passes the check of its drawing. -/
theorem rx_check : rxFrame.check 8 (switched (loaded uartRxSm (uartRx 1)) 2) [] [(1, [.ofText "hgfedcba________________________"])] = true := by
  decide +kernel

/-- The host's writes load the receiver. -/
theorem rx_loads : Boots (loadW uartRxSm (uartRx 1)) (loaded uartRxSm (uartRx 1)) := ⟨by decide +kernel, by decide +kernel⟩

/-- **The eye of the receiver.** From reset, over the SPI pins: load the receiver and switch it on.
For every waveform on RX that is high until then and fits the drawing, whatever it does in the free
clocks and however long it is idle, the byte is in the RX FIFO at the end. -/
theorem uart_rx_drawn (gap : Nat → Nat) (β : Nat → Bool) {s : List (Nat × BitVec 20)}
    (hs : highUntil (onClock (loadW uartRxSm (uartRx 1)) 0) s = true)
    (hin : rxFrame.Fits gap β fun t => extAt s (onClock (loadW uartRxSm (uartRx 1)) 0 + t)) :
    rxOfR (onPins (sessionW (loadW uartRxSm (uartRx 1)) 1 [] 2 []) (rxFrame.clocks gap - 3) (.stimulus s)).2.1.chip uartRxSm =
      [wordOf β 32 (.ofText "hgfedcba________________________")] :=
  (Drawing.on_pins (sm := 1) (mask := 2) (fs := []) rx_loads (by decide +kernel) rx_check gap β hs hin).2 _ (List.mem_singleton.mpr rfl)

/-! ## Any number of bytes -/

/-- The line at rest, for one clock or for any longer time. -/
def rxIdle : Piece := { d := .ofText 1 0 [(.hears, uartRxPin, "-:")] }

/-- One byte in 80 clocks: start bit, bits 0 to 7, stop bit, with the levels that `rxFrame` asks
for. -/
def rxByte : Piece :=
  { d := .ofText 1 0 [(.hears, uartRxPin, "_???????????a???????b???????c???????d???????e???????f???????g???????h???????----")]
    rx := [.ofText "hgfedcba________________________"] }

/-- After a byte X has run out, so its 32 bits have changed together since the program was
loaded. -/
theorem rx_hears : hears 8 (switched (loaded uartRxSm (uartRx 1)) 2) 1 [List.range 32] [] [] [rxIdle, rxByte] = true := by decide +kernel

/-- **Any number of bytes.** From reset, over the SPI pins: load the receiver and switch it on. Then
bytes come in, each right after the last one or after a pause of any length, and in its free clocks
the line may do anything. Meanwhile the host reads the RX FIFO as often as it likes. If no byte was
lost, as the debug flags say at the end, the host has read the bytes in their order, but for those
that are still in the FIFO. `Hears` says it in full, and `Hears.reading` for a host that only
reads. -/
theorem uart_rx_stream : Hears [rxIdle, rxByte] (loadW uartRxSm (uartRx 1)) 1 2 := hears_on_pins rx_loads rx_hears

/-! ## What the check refuses

The right pictures with one mistake each. -/

/-- Bits 0 and 1 in the wrong order. -/
example : (Drawing.ofText 8 1 [(.drives, uartTxPin, "-_bacdefgh---")]).check 32 (switched (loaded uartTxSm (uartTx 1)) 1)
    [(0, .ofText "543210zyxwvutsrqponmlkjihgfedcba")] [] = false := by decide +kernel

/-- The start bit one clock later. -/
example : (Drawing.ofText 8 2 [(.drives, uartTxPin, "-_abcdefgh---")]).check 32 (switched (loaded uartTxSm (uartTx 1)) 1)
    [(0, .ofText "543210zyxwvutsrqponmlkjihgfedcba")] [] = false := by decide +kernel

/-- Bit 0 is on the line one clock after the receiver reads it. -/
example : (Drawing.ofText 1 2 [(.hears, uartRxPin,
    "-:_????????????a??????b???????c???????d???????e???????f???????g???????h???????----------")]).check 8
    (switched (loaded uartRxSm (uartRx 1)) 2) [] [(1, [.ofText "hgfedcba________________________"])] = false := by decide +kernel

/-- The line may stay low for any time in the start bit. -/
example : (Drawing.ofText 1 2 [(.hears, uartRxPin,
    "-:_:???????????a???????b???????c???????d???????e???????f???????g???????h???????----------")]).check 8
    (switched (loaded uartRxSm (uartRx 1)) 2) [] [(1, [.ofText "hgfedcba________________________"])] = false := by decide +kernel

end Wave.Uart
