import Wave.Uart
import Corollary.Programs

/-!
# Two back-to-back bytes

The theorems about many frames have a number of premises. Here is an example of each of the two in
which all of them hold.

`two_bytes` is about `Drawing.frames_on_pins`. The drawing is a UART frame at 40 clocks per bit, and
the program is the one that `draw prove` finds for it. The host writes the second byte while the
first one is on the line, so the second frame begins in the clock in which the program is back at
its `pull`.

`two_bytes_heard` is about `hears_on_pins`, with the shipped receiver at 8 clocks per bit. RX has
the right level for one clock of each bit, in which the receiver looks, and the wrong one in the
seven clocks before it.
-/

namespace Wave.TwoBytes

open Corollary Corollary.Asm Corollary.Programs Corollary.Lanes Corollary.Proofs Rtl Rtl.Chip

set_option maxRecDepth 100000

/-- One byte: a pause, start bit, bits 0 to 7, stop bit and a pause, 40 clocks per cell and 1 more
for the first. -/
def frame : Drawing := .ofText 40 1 [(.drives, 1, "--_abcdefgh---")]

/-- A transmitter, 8 cycles per bit. The delay at its `pull` is the stop bit and the pause. -/
def sender : Firmware :=
  { program :=
      { name := "two_bytes"
        lines :=
        [ { stmt := .pull false true, delay := 15 }
        , { stmt := .set .pins 0 }
        , { stmt := .set .y 7, delay := 6 }
        , { label := some "bit", stmt := .out .pins 1, delay := 6 }
        , { stmt := .jmp .decY "bit" }
        , { stmt := .set .pins 1 } ] }
    config := { clkdiv := 5, exec := { wrapTop := 5 }, pins := { outBase := 1, setBase := 1, outCount := 1, setCount := 1 } }
    init := [.set .pins 1, .set .pindirs 1] }

/-- The host's writes load the transmitter. -/
theorem loads : Boots (loadW 0 sender) (loaded 0 sender) := ⟨by decide +kernel, by decide +kernel⟩

/-- After 445 clocks the program is back at its `pull`. Y has run out by then, so its 32 bits have
changed since the program was loaded. -/
theorem again : frame.again 8 (switched (loaded 0 sender) 1) 0 [List.range' 32 32] 445 (.ofText "________________________hgfedcba") [] = true := by
  decide +kernel

/-- Any number of bytes, at any times once the machine is on. -/
theorem frames : frame.Repeats 445 5 (loadW 0 sender) 0 1 (.ofText "________________________hgfedcba") [] :=
  Drawing.frames_on_pins loads (by decide +kernel) again

/-- The host writes "H" and "i" and waits. -/
def session : List SpiAct := [.write (Reg.txf 0) 0x48, .write (Reg.txf 0) 0x69, .rest 700]

/-- The bits of the two bytes. -/
def bits (v : Nat) (i : Nat) : Bool := v.testBit i

/-- **Two bytes at the RTL pins.** With `K` the clock in which the machine is on, "H"
begins in clock `K + 330` and "i" in clock `K + 775`, 445 clocks later. "i" is as drawn in all 561
clocks of the drawing, and "H" until the start bit of "i", 526 clocks. In all clocks before and
after them TX is high. -/
theorem two_bytes :
    let out := outIn (loopF ((bootThen (loadW 0 sender) 1 session).flatMap SpiAct.wave) 0 resetF (.stimulus [])).1
    let K := onClock (loadW 0 sender) 0
    (∀ c t, frame.At (fun _ => 0) c t → (t < 526 → frame.Shown (bits 0x48) c (out (K + 330 + t))) ∧ frame.Shown (bits 0x69) c (out (K + 775 + t))) ∧
      ∀ t, t < 1355 → ¬ (330 ≤ t ∧ t < 1220) → pinDrive 1 (out (K + t)) = some true := by
  have hs : highUntil (onClock (loadW 0 sender) 0) [] = true := by decide +kernel
  have h := frames session [bits 0x48, bits 0x69] [] (by decide +kernel) (by decide +kernel) hs
  have hc := (bootThen_run loads 0 [] 1 hs (xs := session) (fun a ha => by simp [session] at ha) rfl).2.1
  rw [show loadW 0 sender ++ txW (0 : Fin 3) [] = loadW 0 sender from List.append_nil _] at hc
  have clean : ∀ s : SMState, (s.txOver = false ∧ s.rxUnder = false ∧ s.rxStall = false) → Clean s := fun _ h => ⟨h.1, h.2.1, h.2.2⟩
  obtain ⟨h1, h2, -⟩ := h (clean _ (by rw [hc]; decide +kernel)) (by decide +kernel) fun i β _ c t _ _ => by
    refine ⟨fun l hl hs => ?_, fun p hp _ => ?_⟩
    · obtain rfl := List.mem_singleton.mp hl
      exact absurd hs (by decide)
    · exact (by decide : ∀ p, p < 20 → (BitVec.allOnes 20).getLsbD p = true) p hp
  have s0 : frameAt 445 5 (fun i => ((arrivals 3 session).map (·.1)).getD i 0) 0 = 330 := by decide +kernel
  have s1 : frameAt 445 5 (fun i => ((arrivals 3 session).map (·.1)).getD i 0) 1 = 775 := by decide +kernel
  have width : frame.width = 14 := by decide +kernel
  have wide : frame.start (fun _ => 0) frame.width = 561 := by decide +kernel
  have kept : ∀ c, c < 14 → 0 < frame.kept c ∧ (446 < frame.start (fun _ => 0) (c + 1) → frame.kept c = 81) := by decide +kernel
  have long : 3 + lasting session = 1355 := by decide +kernel
  have inside : ∀ c t, frame.At (fun _ => 0) c t → t < 561 ∧ 0 < frame.kept c ∧ (446 ≤ t → frame.kept c = 81) := fun c t hc => by
    have h3 := frame.start_le (fun _ => 0) hc.1
    rw [wide] at h3
    have h4 := hc.2.2
    have h5 := kept c (width ▸ hc.1)
    exact ⟨by omega, h5.1, fun h => h5.2 (by omega)⟩
  refine ⟨fun c t hc => ⟨fun ht => ?_, ?_⟩, fun t ht hn => ?_⟩
  · have h3 : _ < _ → (0 + 1 < 2 → _ < _) → frame.Shown (bits 0x48) c (outIn _ (onClock (loadW 0 sender) 0 + frameAt 445 5 _ 0 + t)) := h1 0 _ rfl c t hc
    dsimp only at h3
    rw [s0, s1, long] at h3
    have := inside c t hc
    exact h3 (by omega) fun _ => by omega
  · have h3 : _ < _ → (1 + 1 < 2 → _ < _) → frame.Shown (bits 0x69) c (outIn _ (onClock (loadW 0 sender) 0 + frameAt 445 5 _ 1 + t)) := h1 1 _ rfl c t hc
    dsimp only at h3
    rw [s1, long] at h3
    have := inside c t hc
    exact h3 (by omega) fun h => absurd h (by omega)
  · refine h2 t ht (fun i hi => ?_) (fun _ => false) _ (List.mem_singleton.mpr rfl) (by decide)
    have h3 : frameAt 445 5 (fun i => ((arrivals 3 session).map (·.1)).getD i 0) i = 330 + 445 * i := by
      match i, hi with
      | 0, _ => exact s0
      | 1, _ => exact s1
    have h4 : i < 2 := hi
    show ¬ (onClock (loadW 0 sender) 0 + frameAt 445 5 _ i ≤ _ ∧ _ < onClock (loadW 0 sender) 0 + frameAt 445 5 _ i + 445)
    rw [h3]
    omega

/-! ## Two bytes heard -/

open Wave.Uart

/-- The writes that load the receiver. -/
abbrev writes : List (BitVec 7 × Word) := loadW uartRxSm (uartRx 1)

/-- The byte `v` on RX from clock `k` on. The receiver looks at bit `i` in clock `k + 12 + 8 * i`,
and in the seven clocks before RX has the other level. -/
def line (k v : Nat) : List (Nat × BitVec 20) :=
  let rx := fun b : Bool => if b then BitVec.allOnes 20 else ~~~(1#20 <<< uartRxPin)
  (k, rx false) :: ((List.range 8).flatMap fun i => [(k + 5 + 8 * i, rx !(bits v i)), (k + 12 + 8 * i, rx (bits v i))]) ++
    [(k + 69, rx false), (k + 76, rx true)]

/-- "H" comes in the clock in which the receiver is on, and "i" 80 clocks later. -/
def stimulus : List (Nat × BitVec 20) := line (onClock writes 0) 0x48 ++ line (onClock writes 0 + 80) 0x69

/-- The host waits and reads twice. -/
def reading : List SpiAct := [.rest 200, .read (Reg.rxf 1), .read (Reg.rxf 1)]

/-- What comes: two bytes, and then nothing until the host is done. -/
def played : List Played := [⟨rxByte, bits 0x48, fun _ => 0⟩, ⟨rxByte, bits 0x69, fun _ => 0⟩, ⟨rxIdle, bits 0, fun _ => 694⟩]

set_option maxHeartbeats 0 in
/-- **Two bytes at the RTL pins, heard.** The host reads "H" and "i", each in the upper
eight bits of its word, over SPI. -/
theorem two_bytes_heard :
    let xs := bootThen writes 2 reading
    let run := loopF (xs.flatMap SpiAct.wave) 0 resetF (.stimulus stimulus)
    readsOf (Reg.rxf 1) xs (seesF xs 0 resetF (.stimulus stimulus)) ++ (rxOfR run.2.1.chip 1).map onMiso = [onMiso 0x48000000, onMiso 0x69000000] := by
  have hs : highUntil (onClock writes 0) stimulus = true := by decide +kernel
  have hc := (bootThen_run rx_loads 1 [] 2 hs (xs := reading) (fun a ha => by
    simp only [reading, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or, or_self, SpiAct.read.injEq] at ha
    subst ha; decide) rfl).2.1
  rw [show writes ++ txW (1 : Fin 3) [] = writes from List.append_nil _] at hc
  have clean : ∀ s : SMState, (s.txOver = false ∧ s.rxUnder = false ∧ s.rxStall = false) → Clean s := fun _ h => ⟨h.1, h.2.1, h.2.2⟩
  have flags : Clean ((absR (loopF ((bootThen writes 2 reading).flatMap SpiAct.wave) 0 resetF (.stimulus stimulus)).2.1.chip).sm (1 : Fin 3)) :=
    clean _ (by rw [hc]; decide +kernel)
  have fits : ∀ (p : Played) (e : Nat), AlongC (fun c t => p.piece.d.Allows p.β c (extAt stimulus (e + t))) (p.piece.d.segments p.gap) 0 →
      p.piece.d.Fits p.gap p.β fun t => extAt stimulus (e + t) := fun p e h => (alongC_segments p.piece.d p.gap).mp h
  refine (uart_rx_stream.reading (fun x hx => ?_) (xs := reading) (ps := played) (s := stimulus) (by decide +kernel) (by decide +kernel) (fun p hp => ?_)
    (by decide +kernel) hs ⟨fits _ _ (by decide +kernel), fits _ _ (by decide +kernel), fits _ _ (by decide +kernel), trivial⟩ flags).2.trans ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> rfl
  · simp only [played, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp
  · decide +kernel

end Wave.TwoBytes
