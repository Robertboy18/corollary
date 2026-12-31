import Corollary.Proofs.Drives
import Corollary.Programs.Spi

/-!
# Both ends of all four SPI modes

SPI sends a bit in each direction at the same time: the controller gives the clock (SCK), its data
goes out on MOSI and the other side's comes in on MISO. There are four *modes*, from two choices:
whether the clock rests low or high (CPOL), and whether a bit is read at the first or at the second
edge (CPHA).

First the controller alone, on machine 0 with its usual pins, eight bits per frame, and MOSI wired
back to MISO. In all four modes (`spi_cpha0` or `spi_cpha1`, with SCK inverted at the pad for CPOL
1):

* `spi_modes_mosi_bits`: at the edges of SCK where the other side reads, MOSI is the word, most
  significant bit first. There are exactly eight of these edges, and SCK rests at the CPOL level
  before and after the frame.
* `spi_modes_loopback`: the word arrives in the RX FIFO.

These are at divider 2, with CS_n (the line that selects the other side) left high.
`spi_selected_div1` is at divider 1, the setting of the firmware that `corollary emit` writes, and
the host selects the target first: CS_n is low, MOSI and SCK are driven, and MOSI has the word as
above. The loopback fails at divider 1 (`spi_loopback_div1_fails`).

Then both ends at once: the controller on machine 0 on the top Pmod row, the target of
`Corollary.Programs.Spi` on machine 1 on the bottom row, wired to each other, with the host driving
CS_n through the controller's machine. One byte goes each way:

* `spi_link_exchange`: the target gets the controller's byte, the controller gets the target's byte,
  and once CS_n is high again the target has let go of MISO and waits to be selected again.
* `spi_link_miso`: MISO at the rising edges of SCK is the target's byte, most significant bit first,
  and it only changes while SCK is low.

All of them hold for every 8-bit word. In the last two, the target's byte is the controller's byte
rotated left by one bit. That way every byte travels in each direction, and at every bit position
all four combinations of MOSI and MISO occur. But only 256 of the 65,536 pairs are run. All of them
would take about ten minutes.
-/

namespace Corollary.Proofs

open Programs

-- the kernel evaluates the runs, and the elaborator must not try to
attribute [local irreducible] runCollect runOps ChipState.step ChipState.hostWrite
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- one evaluation at a time, so that their memory does not add up
set_option Elab.async false

/-- The chip with the SPI controller at divider `d`, switched on, and the word `w` in its TX FIFO. -/
def spiStart (d : Nat) (w : BitVec 8) : ChipState :=
  push (enable (loaded spiSm (spi d 8)) (1 <<< spiSm)) spiSm (w.setWidth 32 <<< 24)

/-- MOSI is wired back to MISO. -/
def spiEnv : Env := .loopback [(spiMosi, spiMiso)]

/-- Enough cycles for one frame: 8 bits of 4 execution cycles each, and a bit more. -/
def spiCycles (d : Nat) : Nat := 8 * 4 * d + 12 * d + 12

/-- One frame with the word `w`. -/
def spiRun (d : Nat) (w : BitVec 8) : List ChipOut × ChipState × Env :=
  runCollect (spiStart d w) spiEnv (spiCycles d)

/-- The word comes back exactly once at divider 3 too. (`spi_modes_loopback` has divider 2.) -/
theorem spi_loopback_word_div3 : ∀ w : BitVec 8, ((spiRun 3 w).2.1.sm spiSm).rx.data = [w.setWidth 32] := by
  intro w
  obtain ⟨r, -, h⟩ := Lanes.collect_all (w := 8) (N := fun _ => spiCycles 3)
    (F := enable (loaded spiSm (spi 3 8)) (1 <<< spiSm)) (ws := [(0, fun w => w.setWidth 32 <<< 24)])
    (p := .loop [(spiMosi, spiMiso)]) (sched := fun _ => []) (segs := Lanes.still 8 (spiCycles 3))
    (P := fun w _ st _ => (st.sm spiSm).rx.data == [w.setWidth 32])
    (st := spiStart 3) (env := fun _ => spiEnv)
    (by decide +kernel) (by decide +kernel) (fun _ => rfl) (fun _ => rfl) w
  exact eq_of_beq h

/-! ## Why reading needs divider 2

At divider 1 a period of SCK is four clocks, and because of the input synchronizer `in pins` sees
MISO two clocks late. So with the wire straight from MOSI to MISO the machine reads the bit before.
To read from a device, SCK has to be at most one eighth of the clock, which is divider 2 or more. -/
/-- At divider 1 the word 0x01 does not come back through the loopback. -/
theorem spi_loopback_div1_fails : ((spiRun 1 0x01).2.1.sm spiSm).rx.data ≠ [(0x01 : BitVec 8).setWidth 32] := by
  decide +kernel

/-! ## All four modes -/

/-- The chip with the controller in mode `2 * cpol + cpha`, switched on, and `w` in its TX FIFO. -/
def spiModeStart (cpol cpha : Bool) (d : Nat) (w : BitVec 8) : ChipState :=
  push (enable (loaded spiSm (spiMode cpol cpha d 8)) (1 <<< spiSm)) spiSm (w.setWidth 32 <<< 24)

/-- One frame in mode `2 * cpol + cpha`. -/
def spiModeRun (cpol cpha : Bool) (d : Nat) (w : BitVec 8) : List ChipOut × ChipState × Env :=
  runCollect (spiModeStart cpol cpha d w) spiEnv (spiCycles d)

/-- The levels of `data` at the edges where `clock` goes to `level`, in order. `idle` is the clock's
level before the trace starts. -/
def sampleAtEdges (level idle : Bool) (clock data : List Bool) : List Bool :=
  let rec go : List Bool → List Bool → Bool → List Bool
    | c :: cs, x :: xs, prev => (if c = level ∧ prev ≠ level then [x] else []) ++ go cs xs c
    | _, _, _ => []
  go clock data idle

/-- The level that SCK goes to at the edge where a bit is read. The first edge of a bit leaves the
resting level `cpol`, and the second one goes back to it. -/
def sampleLevel (cpol cpha : Bool) : Bool := if cpha then cpol else !cpol

/-- What a receiver in the same mode sees at the pads: MOSI at each edge of SCK where it reads, and
the level of SCK in the first and in the last cycle. -/
def spiModeView (cpol cpha : Bool) (d : Nat) (w : BitVec 8) : List Bool × Option Bool × Option Bool :=
  let outs := (spiModeRun cpol cpha d w).1
  let sck := pinTrace outs spiSck
  (sampleAtEdges (sampleLevel cpol cpha) cpol sck (pinTrace outs spiMosi), sck.head?, sck.getLast?)

/-- In every mode and for every byte: MOSI has the bits at the edges where the other side reads, SCK
starts and ends at its resting level, and the byte comes back through the loopback. For each mode,
one evaluation over all bytes shows this. `spi_modes_mosi_bits` and `spi_modes_loopback` say the two
parts. -/
theorem spi_modes (cpol cpha : Bool) (w : BitVec 8) :
    spiModeView cpol cpha 2 w = (msbBits w, some cpol, some cpol) ∧
      ((spiModeRun cpol cpha 2 w).2.1.sm spiSm).rx.data = [w.setWidth 32] := by
  have hF : ∀ cpol cpha : Bool, (enable (loaded spiSm (spiMode cpol cpha 2 8)) (1 <<< spiSm)).sms.size = numSM := by
    decide +kernel
  have hc : ∀ cpol cpha : Bool, Lanes.check (2 ^ 8) (enable (loaded spiSm (spiMode cpol cpha 2 8)) (1 <<< spiSm))
      (fun _ => []) (fun _ => spiCycles 2) (Lanes.still 8 (spiCycles 2))
      [Lanes.start 8 (enable (loaded spiSm (spiMode cpol cpha 2 8)) (1 <<< spiSm))
        [(0, fun w => w.setWidth 32 <<< 24)] (.loop [(spiMosi, spiMiso)]) .idle] (List.range (2 ^ 8))
      (fun a r x =>
        (Lanes.edgesOf (sampleLevel cpol cpha) (fun x => Lanes.pinOf spiSck x.1) (fun x => Lanes.pinOf spiMosi x.1) r cpol,
          (Lanes.expand (Lanes.mapRuns (fun x => Lanes.pinOf spiSck x.1) r)).head?,
          (Lanes.expand (Lanes.mapRuns (fun x => Lanes.pinOf spiSck x.1) r).reverse).head?,
          (x.st.sm spiSm).rx.data) == (msbBits (BitVec.ofNat 8 a), some cpol, some cpol, [(BitVec.ofNat 8 a).setWidth 32])) =
        true := by
    decide +kernel
  obtain ⟨r, h1, h2⟩ := Lanes.collect_all (N := fun _ => spiCycles 2) (sched := fun _ => []) (ws := [(0, fun w => w.setWidth 32 <<< 24)])
    (p := .loop [(spiMosi, spiMiso)]) (segs := Lanes.still 8 (spiCycles 2)) (P := fun w r st _ =>
      (Lanes.edgesOf (sampleLevel cpol cpha) (fun x => Lanes.pinOf spiSck x.1) (fun x => Lanes.pinOf spiMosi x.1) r cpol,
        (Lanes.expand (Lanes.mapRuns (fun x => Lanes.pinOf spiSck x.1) r)).head?,
        (Lanes.expand (Lanes.mapRuns (fun x => Lanes.pinOf spiSck x.1) r).reverse).head?,
        (st.sm spiSm).rx.data) == (msbBits w, some cpol, some cpol, [w.setWidth 32]))
    (hF cpol cpha) (hc cpol cpha) (st := spiModeStart cpol cpha 2)
    (env := fun _ => spiEnv) (fun _ => rfl) (fun _ => rfl) w
  have h2 := eq_of_beq h2
  simp only [Prod.mk.injEq] at h2
  refine ⟨?_, h2.2.2.2⟩
  have hs : ∀ (level idle : Bool) (clock data : List Bool),
      sampleAtEdges level idle clock data = sampleAtEdges.go level clock data idle := fun _ _ _ _ => rfl
  have he := Lanes.edgesOf_run (level := sampleLevel cpol cpha) (clock := fun x => Lanes.pinOf spiSck x.1)
    (data := fun x => Lanes.pinOf spiMosi x.1) (r := r) (go := sampleAtEdges.go (sampleLevel cpol cpha))
    (fun _ => by simp [sampleAtEdges.go]) (fun _ _ _ _ _ => by rw [sampleAtEdges.go]) cpol
  simp only [spiModeView, spiModeRun, h1, Lanes.pinTrace_expand, Lanes.getLast?_expand, h2.2.1, h2.2.2.1, hs, he, h2.1]

/-- **In every mode MOSI has the word at the edges where the other side reads**, most significant
bit first. There are eight of these edges, and SCK rests at the CPOL level. -/
theorem spi_modes_mosi_bits :
    ∀ cpol cpha : Bool, ∀ w : BitVec 8, spiModeView cpol cpha 2 w = (msbBits w, some cpol, some cpol) :=
  fun cpol cpha w => (spi_modes cpol cpha w).1

/-- **In every mode the word comes back through the loopback**, exactly once. -/
theorem spi_modes_loopback :
    ∀ cpol cpha : Bool, ∀ w : BitVec 8, ((spiModeRun cpol cpha 2 w).2.1.sm spiSm).rx.data = [w.setWidth 32] :=
  fun cpol cpha w => (spi_modes cpol cpha w).2

/-! ## Divider 1, with the target selected -/

/-- The chip with the controller in mode `2 * cpol + cpha` at divider `d`, after the host has pulled
CS_n low (`spiSelect`). -/
def spiSelected (cpol cpha : Bool) (d : Nat) : ChipState :=
  ((applyWrites {} (loadOps spiSm (spiMode cpol cpha d 8) ++ [.write (Reg.smInstr spiSm) spiSelect])).step (BitVec.allOnes 20) none).1

/-- The chip with the controller in mode `2 * cpol + cpha` at divider `d` and CS_n low, switched on,
with `w` in its TX FIFO. -/
def spiSelectedStart (cpol cpha : Bool) (d : Nat) (w : BitVec 8) : ChipState :=
  push (enable (spiSelected cpol cpha d) (1 <<< spiSm)) spiSm (w.setWidth 32 <<< 24)

/-- The controller sends `w` in mode `2 * cpol + cpha` on its pins, in the cycles `outs`. -/
structure SpiSends (cpol cpha : Bool) (w : BitVec 8) (outs : List ChipOut) : Prop where
  /-- In every cycle the chip drives CS_n low, drives MOSI and SCK, and leaves MISO alone. -/
  pins : ∀ o ∈ outs, pinDrive spiCs o = some false ∧ (pinDrive spiMosi o).isSome ∧ (pinDrive spiSck o).isSome ∧ pinDrive spiMiso o = none
  /-- SCK has eight sampling edges, and MOSI at them is the word, most significant bit first. -/
  bits : sampleAtEdges (sampleLevel cpol cpha) cpol (pinTrace outs spiSck) (pinTrace outs spiMosi) = msbBits w
  /-- SCK is at the level `cpol` in the first cycle. -/
  first : (pinTrace outs spiSck).head? = some cpol
  /-- SCK is at the level `cpol` in the last cycle. -/
  last : (pinTrace outs spiSck).getLast? = some cpol

/-- **At divider 1 the controller sends every word to the selected target, in every mode.** MISO is
wired to MOSI. -/
theorem spi_selected_div1 (cpol cpha : Bool) (w : BitVec 8) :
    SpiSends cpol cpha w (runCollect (spiSelectedStart cpol cpha 1 w) spiEnv (spiCycles 1)).1 := by
  have hF : ∀ cpol cpha : Bool, (enable (spiSelected cpol cpha 1) (1 <<< spiSm)).sms.size = numSM := by
    decide +kernel
  have hc : ∀ cpol cpha : Bool, Lanes.check (2 ^ 8) (enable (spiSelected cpol cpha 1) (1 <<< spiSm))
      (fun _ => []) (fun _ => spiCycles 1) (Lanes.still 8 (spiCycles 1))
      [Lanes.start 8 (enable (spiSelected cpol cpha 1) (1 <<< spiSm))
        [(0, fun w => w.setWidth 32 <<< 24)] (.loop [(spiMosi, spiMiso)]) .idle] (List.range (2 ^ 8))
      (fun a r _ => (r.all fun x => decide (pinDrive spiCs x.2.1 = some false ∧ (pinDrive spiMosi x.2.1).isSome ∧
          (pinDrive spiSck x.2.1).isSome ∧ pinDrive spiMiso x.2.1 = none)) &&
        (Lanes.edgesOf (sampleLevel cpol cpha) (fun x => Lanes.pinOf spiSck x.1) (fun x => Lanes.pinOf spiMosi x.1) r cpol,
          (Lanes.expand (Lanes.mapRuns (fun x => Lanes.pinOf spiSck x.1) r)).head?,
          (Lanes.expand (Lanes.mapRuns (fun x => Lanes.pinOf spiSck x.1) r).reverse).head?) ==
            (msbBits (BitVec.ofNat 8 a), some cpol, some cpol)) = true := by
    decide +kernel
  obtain ⟨r, h1, h2⟩ := Lanes.collect_all (N := fun _ => spiCycles 1) (sched := fun _ => []) (ws := [(0, fun w => w.setWidth 32 <<< 24)])
    (p := .loop [(spiMosi, spiMiso)]) (segs := Lanes.still 8 (spiCycles 1)) (P := fun w r _ _ =>
      (r.all fun x => decide (pinDrive spiCs x.2.1 = some false ∧ (pinDrive spiMosi x.2.1).isSome ∧
          (pinDrive spiSck x.2.1).isSome ∧ pinDrive spiMiso x.2.1 = none)) &&
        (Lanes.edgesOf (sampleLevel cpol cpha) (fun x => Lanes.pinOf spiSck x.1) (fun x => Lanes.pinOf spiMosi x.1) r cpol,
          (Lanes.expand (Lanes.mapRuns (fun x => Lanes.pinOf spiSck x.1) r)).head?,
          (Lanes.expand (Lanes.mapRuns (fun x => Lanes.pinOf spiSck x.1) r).reverse).head?) == (msbBits w, some cpol, some cpol))
    (hF cpol cpha) (hc cpol cpha) (st := spiSelectedStart cpol cpha 1) (env := fun _ => spiEnv) (fun _ => rfl) (fun _ => rfl) w
  rw [Bool.and_eq_true] at h2
  obtain ⟨h2, h3⟩ := h2
  have h3 := eq_of_beq h3
  simp only [Prod.mk.injEq] at h3
  have hs : ∀ (level idle : Bool) (clock data : List Bool),
      sampleAtEdges level idle clock data = sampleAtEdges.go level clock data idle := fun _ _ _ _ => rfl
  have he := Lanes.edgesOf_run (level := sampleLevel cpol cpha) (clock := fun x => Lanes.pinOf spiSck x.1)
    (data := fun x => Lanes.pinOf spiMosi x.1) (r := r) (go := sampleAtEdges.go (sampleLevel cpol cpha))
    (fun _ => by simp [sampleAtEdges.go]) (fun _ _ _ _ _ => by rw [sampleAtEdges.go]) cpol
  rw [h1]
  refine ⟨fun o ho => ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ho
    exact of_decide_eq_true (forall_expand (p := fun x : ChipOut × BitVec 20 => decide (pinDrive spiCs x.1 = some false ∧
      (pinDrive spiMosi x.1).isSome ∧ (pinDrive spiSck x.1).isSome ∧ pinDrive spiMiso x.1 = none)) h2 x hx)
  · rw [Lanes.pinTrace_expand, Lanes.pinTrace_expand, hs, he, h3.1]
  · rw [Lanes.pinTrace_expand, h3.2.1]
  · rw [Lanes.pinTrace_expand, Lanes.getLast?_expand, h3.2.2]

/-! ## Controller and target at once -/

/-- The controller and the target loaded and switched on, the target at address 0 and the controller
above it. CS_n is high, as loading leaves it, and `b` waits in the target's FIFO. -/
def spiLinkStart (d : Nat) (b : BitVec 8) : ChipState :=
  let st := loadedAll [(spiTargetSm, spiTarget 1), (spiSm, spiLinkController d)]
  enable (push st spiTargetSm (b.setWidth 32 <<< 24)) ((1 <<< spiSm) ||| (1 <<< spiTargetSm))

/-- What the host does: select the target, give the controller `a`, and let go of the target once
the byte is over. -/
def spiLinkOps (d : Nat) (a : BitVec 8) : List (Nat × HostOp) :=
  [ (2, .write (Reg.smInstr spiSm) spiSelect), (20, .write (Reg.txf spiSm) (a.setWidth 32 <<< 24)),
    (40 + 32 * d, .write (Reg.smInstr spiSm) spiDeselect) ]

/-- One exchange: the controller sends `a` and the target sends `b`. -/
def spiLinkRun (d : Nat) (a b : BitVec 8) : List ChipOut × ChipState × Env :=
  runOps (spiLinkStart d b) (.loopback spiLinkWires) (60 + 32 * d) (spiLinkOps d a)

/-- The controller's RX FIFO, the target's RX FIFO, and whether the target is back at its first
instruction with MISO let go. -/
def spiLinkResult (d : Nat) (a b : BitVec 8) : List Word × List Word × Bool :=
  let st := (spiLinkRun d a b).2.1
  ((st.sm spiSm).rx.data, (st.sm spiTargetSm).rx.data,
   (st.sm spiTargetSm).pc = 0 && !st.shared.pinsDir.getLsbD spiTargetMiso)

/-- Every change of `data` falls into a low phase of `clock`: the clock is low in the cycle before
and in the cycle after the change. -/
def changesWhileLow (clock data : List Bool) : Bool :=
  ((clock.zip data).zip ((clock.zip data).drop 1)).all fun ((c0, x0), (c1, x1)) => x0 == x1 || (!c0 && !c1)

/-- What is on the wires: MISO at the rising edges of SCK, and whether it only changes while SCK is
low. -/
def spiLinkMisoView (d : Nat) (a b : BitVec 8) : List Bool × Bool :=
  let outs := (spiLinkRun d a b).1
  let sck := outs.map (drivenLevel · (spiSckAt spiLinkRow))
  let miso := outs.map (drivenLevel · spiTargetMiso)
  (sampleAtRises sck miso, changesWhileLow sck miso)

/-- `changesWhileLow` can be checked run by run instead of cycle by cycle, if the clock is low
before the first one. -/
theorem changesWhileLow_expand {α : Type _} {clock data : α → Bool} {r : List (Nat × α)}
    (h : Lanes.stepsOf (fun x y : Bool × Bool => x.2 == y.2 || (!x.1 && !y.1)) (false, false)
      (Lanes.mapRuns (fun x => (clock x, data x)) r) = true) :
    changesWhileLow ((Lanes.expand r).map clock) ((Lanes.expand r).map data) = true := by
  rw [← Lanes.stepsOf_expand (fun x => by simp)] at h
  rw [changesWhileLow, List.zip_map', Lanes.map_expand]
  cases he : Lanes.expand (Lanes.mapRuns (fun x => (clock x, data x)) r) with
  | nil => rfl
  | cons x l =>
      rw [he, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
      exact h.2

/-- For every byte `a` from the controller, while the target sends `a` rotated by one bit: both
bytes arrive, the target lets go of MISO at the end, and MISO has the target's bits at the rising
edges of SCK and changes only while SCK is low. One evaluation over all bytes shows this.
`spi_link_exchange` and `spi_link_miso` say the two parts. -/
theorem spi_link (a : BitVec 8) :
    spiLinkResult 4 a (a.rotateLeft 1) = ([(a.rotateLeft 1).setWidth 32], [a.setWidth 32], true) ∧
      spiLinkMisoView 4 a (a.rotateLeft 1) = (msbBits (a.rotateLeft 1), true) := by
  obtain ⟨r, h1, h2⟩ := Lanes.ops_all (w := 8) (N := fun _ => 60 + 32 * 4)
    (F := enable (loadedAll [(spiTargetSm, spiTarget 1), (spiSm, spiLinkController 4)]) 3)
    (ws := [(1, fun a => (a.rotateLeft 1).setWidth 32 <<< 24)]) (p := .loop spiLinkWires) (sched := fun _ => [])
    (segs := Lanes.still 8 (60 + 32 * 4))
    (l := [(2, .exec 0 spiSelect), (20, .push 0 (Lanes.words fun a : BitVec 8 => a.setWidth 32 <<< 24)),
      (40 + 32 * 4, .exec 0 spiDeselect)])
    (P := fun a r st _ => ((st.sm spiSm).rx.data, (st.sm spiTargetSm).rx.data,
        (st.sm spiTargetSm).pc = 0 && !st.shared.pinsDir.getLsbD spiTargetMiso,
        Lanes.edgesOf true (fun x => drivenLevel x.1 (spiSckAt spiLinkRow)) (fun x => drivenLevel x.1 spiTargetMiso) r false,
        Lanes.stepsOf (fun x y : Bool × Bool => x.2 == y.2 || (!x.1 && !y.1)) (false, false)
          (Lanes.mapRuns (fun x => (drivenLevel x.1 (spiSckAt spiLinkRow), drivenLevel x.1 spiTargetMiso)) r)) ==
      ([(a.rotateLeft 1).setWidth 32], [a.setWidth 32], true, msbBits (a.rotateLeft 1), true))
    (st := fun a => spiLinkStart 4 (a.rotateLeft 1)) (env := fun _ => .loopback spiLinkWires) (ops := spiLinkOps 4)
    (by decide +kernel) (by decide +kernel) (fun _ => (Lanes.enable_push (by decide +kernel) 1 _ 3).symm) (fun _ => rfl)
    (fun a => by simp only [List.map_cons, List.map_nil, Lanes.HostAct.at, Lanes.get_words]; rfl) a
  have h2 := eq_of_beq h2
  simp only [Prod.mk.injEq] at h2
  obtain ⟨h3, h4, h5, h6, h7⟩ := h2
  refine ⟨by simp only [spiLinkResult, spiLinkRun, h3, h4, Prod.mk.injEq, true_and]; exact h5, ?_⟩
  simp only [spiLinkMisoView, spiLinkRun, h1, List.map_map, Prod.mk.injEq]
  refine ⟨?_, changesWhileLow_expand h7⟩
  rw [Lanes.map_expand, Lanes.map_expand]
  exact (Lanes.sampleAtRises_expand _ _ r).trans h6

/-- **The bytes cross in both directions, and then the target lets go of the bus.** The controller
is at divider 4 (SCK is one sixteenth of the clock) and the target at divider 1. -/
theorem spi_link_exchange :
    ∀ a : BitVec 8, spiLinkResult 4 a (a.rotateLeft 1) =
      ([(a.rotateLeft 1).setWidth 32], [a.setWidth 32], true) :=
  fun a => (spi_link a).1

/-- **The target sends its byte most significant bit first, one bit for each rising edge of SCK, and
changes MISO only while SCK is low.** -/
theorem spi_link_miso :
    ∀ a : BitVec 8, spiLinkMisoView 4 a (a.rotateLeft 1) = (msbBits (a.rotateLeft 1), true) :=
  fun a => (spi_link a).2

end Corollary.Proofs
