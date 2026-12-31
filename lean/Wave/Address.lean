import Wave.Listen
import Wave.Text
import Corollary.Programs

/-!
# Responding only to the device’s own address

A drawing has one shape, whatever the payload is, so "answer only if the address matches" can't be
one drawing. But it can be a list of them. Here is a device on a serial line at 8 clocks per bit. It
listens for bytes. If one of them is its address, `0x48`, it takes the next word of the host and
sends its low byte. To every other byte it says nothing (`only_when_called`).

The pictures are the line at rest, a call with the answer after it, and one for each bit in which a
byte can first differ from the address. The bits before that one are those of the address, and the
ones after it may be anything. Together the pictures have every byte (`every_byte`), so the theorem
is about every sequence of bytes on the line, back to back or with pauses of any
length. `answers` is a session in which all its premises hold.
-/

namespace Wave.Address

open Corollary Corollary.Lanes Corollary.Proofs Corollary.Programs Rtl Rtl.Chip

set_option maxRecDepth 100000

/-- The pin that the device listens on. -/
def rx : Nat := 2
/-- The pin that the device answers on. -/
def tx : Nat := 1

/-- The program: read eight bits, compare them with Y, and if they are the same send the low byte of
the next word. -/
def program : Asm.Program :=
  { name := "answer"
    lines :=
      [ { label := some "start", stmt := .wait false .pin 0 }
      , { stmt := .set .x 7, delay := 9 }
      , { label := some "read", stmt := .in_ .pins 1 }
      , { stmt := .jmp .decX "read", delay := 6 }
      , { stmt := .mov .x .none .isr }
      , { stmt := .mov .isr .none .null }
      , { stmt := .jmp .xNeY "start" }
      , { stmt := .pull false true }
      , { stmt := .set .x 7 }
      , { stmt := .set .pins 0, delay := 7 }
      , { label := some "send", stmt := .out .pins 1 }
      , { stmt := .jmp .decX "send", delay := 6 }
      , { stmt := .set .pins 1, delay := 6 }
      , { stmt := .out .null 32 } ] }

/-- The program with its settings. Y is the address with its first bit on the left: `0x48` comes in
as `00010010`. -/
def device : Firmware :=
  { program := program
    config := withWrap program
      { clkdiv := 1
        shift := { inShiftRight := false, outShiftRight := true, autopush := false, autopull := false }
        pins := { inBase := BitVec.ofNat 5 rx, setBase := BitVec.ofNat 5 tx, setCount := 1, outBase := BitVec.ofNat 5 tx, outCount := 1 } }
    init := [ .set .pins 1, .set .pindirs 1, .set .y 0b10010 ]
    pins := [("rx", rx), ("tx", tx)] }

/-- The line at rest, for one clock or for any longer time. -/
def idle : Piece := { d := .ofText 1 0 [(.hears, rx, "-:"), (.drives, tx, "-:")] }

/-- The address, and then the answer: its start bit begins three clocks after the stop bit of the
address, and while it is on the line the device does not listen. -/
def call : Piece :=
  { d := .ofText 1 0 [
      (.hears, rx, "_??????????_???????_???????_???????-???????_???????_???????-???????_?????????????\
        ???????????????????????????????????????????????????????????????????????????????--"),
      (.drives, tx, "---------------------------------------------------------------------------------\
        --________aaaaaaaabbbbbbbbccccccccddddddddeeeeeeeeffffffffgggggggghhhhhhhh-------")]
    tx := [.ofText "________________________hgfedcba"] }

/-- A byte that differs from the address, for the first time in bit 0, 1 and so on up to 7. -/
def others : List Piece := [
    "_??????????-????????????????????????????????????????????????????????????????----",
    "_??????????_???????-????????????????????????????????????????????????????????----",
    "_??????????_???????_???????-????????????????????????????????????????????????----",
    "_??????????_???????_???????_???????_????????????????????????????????????????----",
    "_??????????_???????_???????_???????-???????-????????????????????????????????----",
    "_??????????_???????_???????_???????-???????_???????-????????????????????????----",
    "_??????????_???????_???????_???????-???????_???????_???????_????????????????----",
    "_??????????_???????_???????_???????-???????_???????_???????-???????-????????----"].map fun line =>
  { d := .ofText 1 0 [(.hears, rx, line),
      (.drives, tx, "--------------------------------------------------------------------------------")] }

/-- The host's writes load the device. -/
theorem loads : Boots (loadW 0 device) (loaded 0 device) := ⟨by decide +kernel, by decide +kernel⟩

/-- One evaluation for each of the ten pictures. X keeps the last byte, or has run out after an
answer. So its low eight bits may be anything then, and the other bits have changed together. -/
theorem device_hears : hears 8 (switched (loaded 0 device) 1) 0 ((List.range 8).map ([·]) ++ [List.range' 8 24]) [] [] (idle :: call :: others) = true := by
  decide +kernel

/-- **The device answers when it is called, and only then.** From reset, over the SPI pins: load the
program and switch it on. Then bytes come in, in any order, back to back or with pauses
of any length, and RX has the right level in one clock of each bit. Each call takes the next word of
the host, which has to be there, and sends its low byte. After any other byte TX stays high. `Hears`
says it in full. -/
theorem only_when_called : Hears (idle :: call :: others) (loadW 0 device) 0 1 := hears_on_pins loads device_hears

/-- RX in clock `t` of the byte `v`, eight clocks for each bit: start bit, bits 0 to 7, stop bit,
and then the line is at rest. -/
def level (v : BitVec 8) (t : Nat) : Bool := decide (8 ≤ t) && (decide (72 ≤ t) || v.getLsbD (t / 8 - 1))

/-- The byte `v` is in the picture `x`: in each clock RX has the level that the picture shows, or
the picture leaves it open. -/
def has (x : Piece) (v : BitVec 8) : Bool :=
  ((x.d.lines.map (·.cells)).headD []).zipIdx.all fun (cell, t) => match cell with
    | .free => true
    | .low => !level v t
    | .high => level v t
    | .float | .bit .. => false

/-- **Every byte is in one of the pictures**: the address in `call` and every other byte in one of
`others`. -/
theorem every_byte : ∀ v : BitVec 8, (if v = 0x48 then [call] else others).any (has · v) = true := by decide +kernel

/-! ## A session in which every premise holds -/

/-- The bits of `v` as a payload. -/
abbrev bits (v : Nat) : Nat → Bool := v.testBit

/-- The levels of the byte `v` on RX from clock `k` on. The other inputs are high. -/
def byteOn (k : Nat) (v : BitVec 8) : List (Nat × BitVec 20) :=
  (List.range 10).map fun i => (k + 8 * i, if level v (8 * i) then BitVec.allOnes 20 else ~~~(1#20 <<< rx))

/-- "X" comes when the device is on, and then its address. -/
def stimulus : List (Nat × BitVec 20) := byteOn (onClock (loadW 0 device) 1) 0x58 ++ byteOn (onClock (loadW 0 device) 1 + 80) 0x48

/-- "X" is in the picture for the bytes that differ from the address in bit 4 first. The answer is
"i". -/
def played : List Played := [⟨others.getD 4 idle, bits 0, fun _ => 0⟩, ⟨call, bits 0x69, fun _ => 0⟩]

set_option maxHeartbeats 0 in
/-- **"X", and then a call.** The host has written the word `0x69` before it switches the device on,
and then it only waits. "X" gets no answer: TX is high for all of its 80 clocks. The call does: bit
`i` of `0x69` is on TX for eight clocks, from clock 91 + 8 i after the call began. -/
theorem answers :
    let run := loopF ((bootThen (loadW 0 device ++ txW (0 : Fin 3) [0x69]) 1 [.rest 239]).flatMap SpiAct.wave) 0 resetF (.stimulus stimulus)
    (∀ t, t < 80 → pinDrive tx (outIn run.1 (onClock (loadW 0 device) 1 + t)) = some true) ∧
      ∀ i, i < 8 → ∀ j, j < 8 → pinDrive tx (outIn run.1 (onClock (loadW 0 device) 1 + 80 + (91 + 8 * i + j))) = some ((0x69 : Nat).testBit i) := by
  have hs : highUntil (onClock (loadW 0 device) 1) stimulus = true := by decide +kernel
  have hc := (bootThen_run loads 0 [0x69] 1 hs (xs := [.rest 239]) (fun a ha => by simp at ha) rfl).2.1
  have clean : ∀ s : SMState, (s.txOver = false ∧ s.rxUnder = false ∧ s.rxStall = false) → Clean s := fun _ h => ⟨h.1, h.2.1, h.2.2⟩
  have flags : Clean ((absR (loopF ((bootThen (loadW 0 device ++ txW (0 : Fin 3) [0x69]) 1 [.rest 239]).flatMap SpiAct.wave) 0 resetF
      (.stimulus stimulus)).2.1.chip).sm (0 : Fin 3)) := clean _ (by rw [hc]; decide +kernel)
  have fits : ∀ (p : Played) (e : Nat), AlongC (fun c t => p.piece.d.Allows p.β c (extAt stimulus (e + t))) (p.piece.d.segments p.gap) 0 →
      p.piece.d.Fits p.gap p.β fun t => extAt stimulus (e + t) := fun p e h => (alongC_segments p.piece.d p.gap).mp h
  have known : ∀ p ∈ played, p.piece ∈ idle :: call :: others := fun p hp => by
    simp only [played, List.mem_cons (a := p), List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    · exact .tail _ (.head _)
  have words : InTime played 0 (([0x69] : List Word).map (fun v => (0, v)) ++ arrivals 3 [.rest 239]) :=
    ⟨[], _, rfl, rfl, fun _ h => absurd h List.not_mem_nil, [(0, 0x69)], [], rfl, by decide +kernel, fun w hw => by
      obtain rfl := List.mem_singleton.mp hw; exact Nat.zero_le _, rfl⟩
  obtain ⟨⟨h1, h2, -⟩, -⟩ := only_when_called [0x69] [.rest 239] played stimulus (by decide) (by decide) known (by decide +kernel) hs
    ⟨fits _ _ (by decide +kernel), fits _ _ (by decide +kernel), trivial⟩ words flags
  refine ⟨fun t ht => ?_, fun i hi j hj => ?_⟩
  · have at1 : ∀ t, t < 80 → (others.getD 4 idle).d.At (fun _ => 0) t t ∧ ((others.getD 4 idle).d.lines.getD 1 ⟨0, .hears, []⟩).cell t = .high := by
      decide +kernel
    have h3 := h1 t t (at1 t ht).1 ((others.getD 4 idle).d.lines.getD 1 ⟨0, .hears, []⟩) (.tail _ (.head _)) (by decide)
    rw [(at1 t ht).2] at h3
    have h4 : Cell.Shown (bits 0) .drives .high (pinDrive tx (outIn _ (onClock (loadW 0 device) 1 + t))) := h3
    exact h4
  · have at2 : ∀ i, i < 8 → ∀ j, j < 8 → call.d.At (fun _ => 0) (91 + 8 * i + j) (91 + 8 * i + j) ∧
        (call.d.lines.getD 1 ⟨0, .hears, []⟩).cell (91 + 8 * i + j) = .bit i false := by decide +kernel
    have h3 := h2 _ _ (at2 i hi j hj).1 (call.d.lines.getD 1 ⟨0, .hears, []⟩) (.tail _ (.head _)) (by decide)
    rw [(at2 i hi j hj).2] at h3
    have h4 : Cell.Shown (bits 0x69) .drives (.bit i false) (pinDrive tx (outIn _ (onClock (loadW 0 device) 1 + 80 + (91 + 8 * i + j)))) := h3
    exact h4.trans (by simp [bits])

end Wave.Address
