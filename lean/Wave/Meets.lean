import Wave.Page
import Wave.Stream
import Wave.Listen
import Wave.Link

/-!
# What the waveform file guarantees

These are the statements that a theorem about a picture file can make (`Says`), each with the
theorem that gives it from an evaluation. The files that `draw` writes use them. The program is on
machine 0, and the register writes `ws` load it.

* `Piece.OnPins`: one picture from reset.
* `Piece.Repeats`: the picture again and again, whenever the host, once the machine is on, sends the
  next word (`Drawing.Repeats`).
* `Hears` (`Wave.Listen`): pictures back to back, whenever the wires bring them.
* `Piece.Arrives`: two chips on the wires of the picture.
-/

namespace Wave

open Corollary Corollary.Lanes Corollary.Proofs Corollary.Programs Rtl Rtl.Chip

/-- **One picture, from reset, at the RTL pins.** Over the SPI pins the host loads the
program, sends the words of the picture and switches machine 0 on. From this clock on, for every
payload `β`, every length `gap` of the breaks and every waveform `s` on the input pins that fits the
picture, the output pins show the picture, and the RX FIFO has the words of the picture at its end.
Until then the input pins are high, and there is such a waveform for every payload and all lengths
of the breaks. -/
def Piece.OnPins (x : Piece) (ws : List (BitVec 7 × Word)) : Prop :=
  let on := onClock ws x.tx.length
  ∀ (gap : Nat → Nat) (β : Nat → Bool), (∃ s, highUntil on s = true ∧ x.d.Fits gap β fun t => extAt s (on + t)) ∧
    ∀ s, highUntil on s = true → (x.d.Fits gap β fun t => extAt s (on + t)) →
      let r := onPins (sessionW ws 0 (x.tx.map (wordOf β 32)) 1 []) (x.d.clocks gap - 3) (.stimulus s)
      x.d.Shows gap β (fun t => outIn r.1 (on + t)) ∧ rxOfR r.2.1.chip 0 = x.rx.map (wordOf β 32)

/-- **One picture from reset**, for a program that has passed the check. -/
theorem Piece.on_pins {x : Piece} {P : Nat} {ws : List (BitVec 7 × Word)} {st : ChipState} (hb : Boots ws st)
    (hd : (x.d.possible && decide (3 ≤ x.d.clocks fun _ => 0)) = true)
    (h : x.d.check P (switched st 1) (x.tx.map fun f => (0, f)) [(0, x.rx)] = true) : x.OnPins ws := by
  rw [Bool.and_eq_true, decide_eq_true_eq] at hd
  intro gap β
  refine ⟨Drawing.exists_input hd.1 gap β _, fun s hs hin => ?_⟩
  have h1 := Drawing.on_pins (sm := 0) (mask := 1) hb hd.2 h gap β hs hin
  exact ⟨h1.1, h1.2 _ (List.mem_singleton.mpr rfl)⟩

/-- **The picture again and again**, at the RTL pins, whenever the host, once the machine
is on, sends its one word (`Drawing.Repeats`). The program looks for the next word every `div`
clocks from `T` clocks after the start of a frame on. If the word is there by then, the next frame
can begin before the picture is over. What it cuts off are only clocks in which every output is at
rest (`Drawing.restsAt`), and never one of the first `n`: in every session all others come before
the next frame can change a pin, and up to there `Repeats` has the picture as far as the session
goes. So if the picture has no more than `n` clocks, each word gives all of it that comes before the
end of the session, however soon the next one follows. The breaks are at their shortest here. -/
def Piece.Repeats (x : Piece) (ws : List (BitVec 7 × Word)) (T div n : Nat) : Prop :=
  (∃ f, x.tx = [f] ∧ x.d.Repeats T div ws 0 1 f x.rx) ∧
    ∀ (xs : List SpiAct) (i c t : Nat), i + 1 < (arrivals 3 xs).length → x.d.At (fun _ => 0) c t → t < n ∨ x.d.restsAt c = false →
      let start := frameAt T div fun i => ((arrivals 3 xs).map (·.1)).getD i 0
      start i + t < start (i + 1) + x.d.kept c

/-- The check of `n` is about the earliest clock in which the next frame can begin. Words over SPI
are at least 326 clocks apart, so that is `looks div T (327 - div)` (`frameAt_apart`). -/
theorem Piece.repeats {x : Piece} {P : Nat} {ws : List (BitVec 7 × Word)} {st : ChipState} {G : List (List Nat)} {T div n : Nat} {f : Nat → Level} (hb : Boots ws st)
    (hdiv : ((switched st 1).cfg 0).div = div) (hf : x.tx = [f])
    (hn : ((List.range x.d.width).all fun c => decide (x.d.start (fun _ => 0) (c + 1) ≤ looks div T (327 - div)) ||
      decide (x.d.start (fun _ => 0) (c + 1) ≤ looks div T (327 - div) + x.d.kept c) ||
      x.d.restsAt c && decide (n ≤ x.d.start (fun _ => 0) c ∨ n ≤ looks div T (327 - div) + x.d.kept c)) = true)
    (h : x.d.again P (switched st 1) 0 G T f x.rx = true) : x.Repeats ws T div n :=
  ⟨⟨f, hf, Drawing.frames_on_pins hb hdiv h⟩, fun xs i c t hi ht hl => by
    have h0 := frameAt_apart (T := T) (hdiv ▸ (Drawing.again_spec h).waits.div) (arrivals_apart xs 3) hi
    have h1 := List.all_eq_true.mp hn c (List.mem_range.mpr ht.1)
    have h2 := ht.2
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at h1
    simp only [Nat.reduceAdd] at h0 ⊢
    rcases h1 with (h1 | h1) | ⟨h1, h3⟩
    · omega
    · omega
    · rcases hl with hl | hl
      · omega
      · rw [h1] at hl; exact absurd hl (by decide)⟩

/-- The payload bits in the words `fs`. -/
def bitsIn (fs : List (Nat → Level)) : List Nat :=
  fs.flatMap fun f => (List.range 32).filterMap fun i => match f i with
    | .bit j _ => some j
    | .const _ => none

/-- **Two chips on the wires of the picture**, each wire with a pull-up. `wa` loads the program that
shows the picture, and `wb` one that only listens, in two copies of the Verilog. The listener is
switched on, and `g` clocks later the sender. Until then the wires have the levels of the first
column. The listener's program needs `lead` clocks before the first cell, and it has `x.d.lead + g`
of them, so with `lead ≤ x.d.lead` this is about every `g`. Then for every payload `β` the
listener's host finds the words `rx` in its RX FIFO when the picture is over, and every payload bit
that the sender's host has sent is in one of them. -/
def Piece.Arrives (x : Piece) (wa wb : List (BitVec 7 × Word)) (lead : Nat) (rx : List (Nat → Level)) : Prop :=
  (∀ i ∈ bitsIn x.tx, i ∈ bitsIn rx) ∧ ∀ (g : Nat) (β : Nat → Bool), lead ≤ x.d.lead + g →
    let sender := (onPins (sessionW wa 0 (x.tx.map (wordOf β 32)) 1 []) (x.d.clocks (fun _ => 0) - 3) (.stimulus [])).1
    let wires := x.d.joined (fun t => outIn sender (onClock wa x.tx.length + t)) (onClock wb 0) g (x.d.clocks (fun _ => 0) + g)
    rxOfR (onPins (sessionW wb 0 [] 1 []) (x.d.clocks (fun _ => 0) + g - 3) (.stimulus wires)).2.1.chip 0 = rx.map (wordOf β 32)

/-- **Two chips on the wires of the picture**, for two programs that have passed their checks. -/
theorem Piece.arrives {x : Piece} {P lead : Nat} {wa wb : List (BitVec 7 × Word)} {sa sb : ChipState} {rx : List (Nat → Level)} (ba : Boots wa sa) (bb : Boots wb sb)
    (hd : (x.d.sends && decide (3 ≤ (x.d.clocks fun _ => 0) ∧ 3 ≤ ((x.d.heard lead).clocks fun _ => 0) ∧ ∀ i ∈ bitsIn x.tx, i ∈ bitsIn rx)) = true)
    (ha : x.d.check P (switched sa 1) (x.tx.map fun f => (0, f)) [] = true) (h : (x.d.heard lead).check P (switched sb 1) [] [(0, rx)] = true) : x.Arrives wa wb lead rx := by
  rw [Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨h1, h2, h3, h4⟩ := hd
  exact ⟨h4, fun g β hg => Drawing.arrives (ma := 0) (mb := 0) (ka := 1) (kb := 1) h1 h2 h3 ba bb ha h hg β _ (List.mem_singleton.mpr rfl)⟩

end Wave
