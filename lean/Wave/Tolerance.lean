import Wave.Uart

/-!
# UART sender timing tolerance

`uart_rx_tolerates`: the shipped receiver, at 8 clocks per bit, gets every byte right from every
sender whose bit time is more than 68/9 and at most 76/9 of its clocks, which is 5.5 % too fast to
5.5 % too slow, whenever the frame comes. That's for a start bit that begins right at a clock. If it
begins somewhere between two clocks, 69/9 to 76/9 is enough.

This is a corollary of the drawing of the receiver (`uart_rx_drawn`), which asks for the right level
in the first clock of the start bit, in one clock of each data bit and from the middle of the stop
bit on.
-/

namespace Wave.Uart

open Corollary Corollary.Lanes Corollary.Proofs Corollary.Programs Rtl.Chip

/-- The level of an 8N1 line (8 data bits, no parity, one stop bit) in clock `t` of a frame, for a
sender with `p / q` clocks per bit. Clock 0 is the first one in which the start bit is seen. Its
falling edge was `r / q` of a clock before that. -/
def sentAt (p q r : Nat) (β : Nat → Bool) (t : Nat) : Bool :=
  let i := (t * q + r) / p
  if i = 0 then false else if i ≤ 8 then β (i - 1) else true

/-- The input pins with RX at the level `v` and the others high. -/
def rxAt (v : Bool) : BitVec 20 := if v then BitVec.allOnes 20 else BitVec.allOnes 20 ^^^ 1#20 <<< uartRxPin

/-- In `rxAt v` the RX pin has the level `v`, and every other pin is high. -/
theorem getLsbD_rxAt (v : Bool) : ∀ p, p < 20 → (rxAt v).getLsbD p = (v || decide (p ≠ uartRxPin)) := by
  cases v <;> decide

/-- The columns of the drawing: the idle line, the first clock of the start bit, one clock in each
data bit, the line from the middle of the stop bit on, and otherwise anything. -/
theorem rxFrame_cells : ∀ c, c < rxFrame.width → ∀ l ∈ rxFrame.lines,
    l.cell c = .free ∨ c = 0 ∧ l.cell c = .high ∨ c = 1 ∧ l.cell c = .low ∨
      (∃ j, j < 8 ∧ c = 8 * j + 13 ∧ l.cell c = .bit j false) ∨ 77 ≤ c ∧ l.cell c = .high := by
  decide +kernel

/-- The drawing has one clock per cell and two more for the first one, a break mark after that, and
no line but RX. -/
theorem rxFrame_shape : rxFrame.unit = 1 ∧ rxFrame.lead = 2 ∧ rxFrame.breaks = [0] ∧ ∀ l ∈ rxFrame.lines, l.pin = uartRxPin ∧ l.side = .hears := by
  decide +kernel

/-- The clock in which column `c + 1` begins, if the line is idle for `gap 0` more clocks. -/
theorem rxFrame_start (gap : Nat → Nat) : ∀ c, rxFrame.start gap (c + 1) = 3 + gap 0 + c := by
  obtain ⟨h1, h2, h3, _⟩ := rxFrame_shape
  intro c
  induction c with
  | zero => simp [Drawing.start, Drawing.len, h1, h2, h3]
  | succ c ih => rw [Drawing.start, ih]; simp [Drawing.len, h1, h3]; omega

/-- The drawing of the receiver has at least one line. -/
theorem rxFrame_nonempty : rxFrame.lines ≠ [] := by decide +kernel

/-- **The tolerance of the receiver.** From reset, over the SPI pins: load the receiver and switch
it on. The line is idle for `3 + idle` clocks, for any `idle`, and then a sender with `p / q` clocks
per bit sends the byte whose bits are `β`. Its start bit begins `r / q` of a clock before the first
clock in which it is seen. If the bit time is not too short (`fast`) and not too long (`slow`), the
byte is in the RX FIFO 86 clocks after that clock. For `r = 0` the two say
`68 / 9 < p / q ≤ 76 / 9`, and `69 / 9 ≤ p / q ≤ 76 / 9` is enough for every `r`. -/
theorem uart_rx_tolerates {p q r : Nat} (hr : r < q) (fast : 68 * q + r < 9 * p) (slow : 9 * p ≤ 76 * q + r) (idle : Nat) (β : Nat → Bool)
    {s : List (Nat × BitVec 20)} (hs : highUntil (onClock (loadW uartRxSm (uartRx 1)) 0) s = true)
    (hin : ∀ t, extAt s (onClock (loadW uartRxSm (uartRx 1)) 0 + t) = rxAt (decide (t < 3 + idle) || sentAt p q r β (t - (3 + idle)))) :
    rxOfR (onPins (sessionW (loadW uartRxSm (uartRx 1)) 1 [] 2 []) (rxFrame.clocks (fun _ => idle) - 3) (.stimulus s)).2.1.chip uartRxSm =
      [wordOf β 32 (.ofText "hgfedcba________________________")] := by
  refine uart_rx_drawn (fun _ => idle) β hs fun c t ht => ?_
  obtain ⟨hc, h1, h2⟩ := ht
  have hp : 0 < p := by omega
  simp only [hin]
  constructor
  · intro l hl _
    rw [(rxFrame_shape.2.2.2 l hl).1, getLsbD_rxAt _ _ (by decide)]
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.or_false]
    -- the clock of column `c`, counted from the start of the frame
    have clock : ∀ k, c = k + 1 → t < 3 + idle → False := fun k hk h => by subst hk; rw [rxFrame_start] at h1; omega
    have after : ∀ k, c = k + 1 → t - (3 + idle) = k := fun k hk => by subst hk; rw [rxFrame_start] at h1 h2; omega
    rcases rxFrame_cells c hc l hl with h | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨j, hj, rfl, h⟩ | ⟨h77, h⟩ <;> rw [h]
    · trivial
    · rw [rxFrame_start] at h2
      simp only [Cell.Allows, show t < 3 + idle by omega, decide_true, Bool.true_or]
    · simp only [Cell.Allows, decide_eq_false (clock 0 rfl), after 0 rfl, Bool.false_or, sentAt, Nat.zero_mul, Nat.zero_add,
        Nat.div_eq_of_lt (show r < p by omega), ite_true]
    · have hi : ((8 * j + 12) * q + r) / p = j + 1 := by
        have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.div_eq_of_lt_le (by omega) (by omega)
      simp only [Cell.Allows, decide_eq_false (clock _ rfl), after _ rfl, Bool.false_or, sentAt, hi]
      simp [show j + 1 ≤ 8 by omega]
    · obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
      have hi : 9 ≤ (k * q + r) / p := (Nat.le_div_iff_mul_le hp).mpr (Nat.le_trans slow (Nat.add_le_add_right (Nat.mul_le_mul_right q (by omega)) r))
      simp only [Cell.Allows, decide_eq_false (clock _ rfl), after _ rfl, Bool.false_or, sentAt]
      simp [show ¬ (k * q + r) / p = 0 by omega, show ¬ (k * q + r) / p ≤ 8 by omega]
  · intro p' hp' hn
    obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ rxFrame_nonempty
    obtain ⟨h3, h4⟩ := rxFrame_shape.2.2.2 l hl
    have : p' ≠ uartRxPin := fun h => hn l hl h4 (h3.trans h.symm)
    rw [getLsbD_rxAt _ _ hp']
    simp [this]

end Wave.Uart
