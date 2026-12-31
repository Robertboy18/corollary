import Pio.Manual
import Rtl.ChipP

/-!
# Comparing programs at the RTL pins

This file carries the comparison with the RP2040 to the chip’s pins. From reset, the host loads
any program memory, any three configurations, any start addresses and up to four words for every TX
FIFO through the SPI pins, and switches machines on. Then it does what it likes: it writes to the TX
FIFOs, the IRQ flags and the instruction registers, reads the RX FIFOs and waits, in any order and
number. `onBoard` is a PIO block of the RP2040 in the place of the chip, beside the same
environment, and `Plays` says that the Verilog does the same. The output pins are the same in every
clock, and on MISO the host reads the words that the RX FIFOs of the block give.

**The machines of the chip do what those of the RP2040 do, but the levels of the pins reach them
sooner.** On the RP2040 a level at a pad is seen after three clocks, or after one with the
synchronizer bypassed (`Inlet`). On the chip it's two clocks, and what the machines read of GPIO 8
to 14, the output pins, is the output register itself (`Block.sees`). So there are two kinds of
theorems.

* `chip_on_pins`, `calm_chip_on_pins` and `prompt_chip_on_pins` have a block that gets its levels as
  the chip does (`asChip`). They ask nothing of the pins.
* `every_on_pins`, `calm_on_pins` and `prompt_on_pins` have the RP2040 with its own way in
  (`asRp2040`). They ask that the program never looks at a GPIO in a clock in which the two ways
  give it another level (`steady`). A program that looks at no pin always meets this
  (`blind_on_pins`). For one that looks only at pins which the chip doesn't drive, `inputs_on_pins`
  needs no such condition: the Verilog does what the RP2040 does when every input changes one clock
  earlier, if none of these pins bypasses its synchronizer on the RP2040. `Pio/Differences.lean` has
  a program for which the condition fails, and there the two do differ.

The first of each kind is about the programs that are `Manual` and has no condition on the machines.
Autopush and autopull are off, the datasheet gives every word a meaning, none runs data as an
instruction, and one machine is on, or no instruction waits for an IRQ flag or clears one. The
others are about all programs, and ask that the run of the block passes a check on every clock:
`calmClock`, or `promptClock` for an RP2040 whose autopull doesn't wait.

The block doesn't boot over the SPI pins. It starts in the state in which the host has left the
chip, with its clock dividers at the same place, and while the chip is loaded its pins show what
those of the chip do. The order of an access of the host and the machines in one clock is that of
the chip, too.
-/

namespace Pio

open Corollary (ChipState ChipOut GpioCfg HostOp Env)
open Rtl.Chip (runL sessionOps withSync beside Blind atRest rxOfR txW SpiAct loopF resetF seesF readsM onMiso)

/-! ## A block of the RP2040 in the place of the chip -/

/-- The pins of the chip, driven by the block: GPIO 0 to 7 are the bidirectional pins `uio`, GPIO 8
to 14 the output pins `uo_out[7:1]`. `g` says what the host has inverted between the block and the
pads. On the RP2040 these are the overrides OUTOVER and OEOVER of a GPIO (2.19.6.1). -/
def Block.ports (b : Block) (g : GpioCfg) : ChipOut :=
  { uioOut := b.out.extractLsb' 0 8 ^^^ g.outInv.extractLsb' 0 8, uioOe := b.dir.extractLsb' 0 8 ^^^ g.oeInv,
    uoOut := b.out.extractLsb' 8 7 ^^^ g.outInv.extractLsb' 8 7 }

/-- The levels at the GPIOs when the pins show `o` and `pads` is at GPIO 0 to 7 and 15 to 19,
inverted where `g` says so (INOVER). GPIO 8 to 14 are the output pins of the chip, which nothing
else drives, so there it's what `o` drives. On the RP2040 that takes an output driver that is on, by
the direction or by OEOVER. The other GPIOs are low. -/
def levelsAt (g : GpioCfg) (o : ChipOut) (pads : BitVec 20) : BitVec 32 :=
  ((pads ^^^ g.inInv).setWidth 32 &&& 0x000F80FF#32) ||| (o.uoOut.setWidth 32 <<< 8)

/-- What the programs of the chip see where those of the RP2040 see `i.seen`: GPIO 0 to 7 and 15 to
19 right behind the synchronizer, and for GPIO 8 to 14 the register that drives them, in the same
clock and before it is inverted. -/
def Block.sees (b : Block) (i : Inlet) : BitVec 32 := (i.sync2 &&& 0x000F80FF#32) ||| (b.out &&& 0x00007F00#32)

/-- A block that moves by `clock`, a function of the levels that its machines see, with these levels
as on the RP2040. -/
def asRp2040 (clock : BitVec 32 → Option Bus → Block → Option Block) (i : Inlet) (bus : Option Bus) (b : Block) : Option Block := clock i.seen bus b

/-- A block that moves by `clock`, a function of the levels that its machines see, with these levels
as on the chip. -/
def asChip (clock : BitVec 32 → Option Bus → Block → Option Block) (i : Inlet) (bus : Option Bus) (b : Block) : Option Block := clock (b.sees i) bus b

/-- `asRp2040` in the clocks in which every GPIO at which a machine looks has the same level for the
RP2040 and for the chip, and `none` elsewhere. -/
def steady (c : Fin 3 → Config) (mem : BitVec 5 → BitVec 16) (on : Fin 3 → Bool) (clock : BitVec 32 → Option Bus → Block → Option Block) (i : Inlet)
    (bus : Option Bus) (b : Block) : Option Block :=
  if b.gpios c mem on &&& (i.seen ^^^ b.sees i) = 0 then clock i.seen bus b else none

/-- What the host gets for the access that the block serves in this clock: for a read, the first
word of the RX FIFO. It is `none` when the FIFO is empty: "the data returned to the system on a read
from an empty FIFO is undefined" (table 382). -/
def Block.reads (b : Block) : Option Bus → List (Option (BitVec 32))
  | some (.pop m) => [(b.get m).s.rx.head?]
  | _ => []

/-- What a closed loop shows: the output pins on every clock, the words that the host reads, and the
block and the environment at the end. -/
structure Trace where
  pins : List ChipOut
  words : List (Option (BitVec 32))
  block : Block
  env : Env

/-- The block `b` in a closed loop with `env` from clock `k` on, for one clock per entry of `bus`,
the accesses of the host. In every clock `env` sees the pins and sets the levels at the pads, and
these go into the registers `i`. `bypass` is INPUT_SYNC_BYPASS. `clock` is what the block does in a
clock, with these registers before it: `asRp2040`, `asChip` or `steady` of `Block.clock`,
`calmClock` or `promptClock`. -/
def board (g : GpioCfg) (bypass : BitVec 32) (clock : Inlet → Option Bus → Block → Option Block) :
    List (Option Bus) → Nat → Inlet → Block → Env → Option Trace
  | [], _, _, b, env => some ⟨[], [], b, env⟩
  | a :: bus, k, i, b, env =>
      (clock i a b).bind fun b' =>
        (board g bypass clock bus (k + 1) (i.clock bypass (levelsAt g (b.ports g) (env.pads k (b.ports g)).1)) b' (env.pads k (b.ports g)).2).map fun r =>
          ⟨b.ports g :: r.pins, b.reads a ++ r.words, r.block, r.env⟩

/-- The registers of the way in and the environment after clocks in which the pins show `os`, from
clock `k` on. -/
def arrive (g : GpioCfg) (bypass : BitVec 32) : List ChipOut → Nat → Inlet → Env → Inlet × Env
  | [], _, i, env => (i, env)
  | o :: os, k, i, env => arrive g bypass os (k + 1) (i.clock bypass (levelsAt g o (env.pads k o).1)) (env.pads k o).2

/-- The words `got` are the words `words`. Where `words` leaves one open, `got` may have any. -/
def Tells : List (Option (BitVec 32)) → List (BitVec 32) → Prop
  | [], [] => True
  | w :: words, v :: got => (∀ u, w = some u → v = u) ∧ Tells words got
  | _, _ => False

/-- If `Tells` holds for two pairs of lists, it also holds for the joined lists. -/
theorem Tells.append : ∀ {a : List (Option (BitVec 32))} {b : List (BitVec 32)} {a' : List (Option (BitVec 32))} {b' : List (BitVec 32)},
    Tells a b → Tells a' b' → Tells (a ++ a') (b ++ b')
  | [], [], _, _, _, h' => h'
  | _ :: _, _ :: _, _, _, h, h' => ⟨h.1, h.2.append h'⟩
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim

/-- If no word is left open, `Tells` means that the two lists are the same. -/
theorem tells_some : ∀ {l got : List (BitVec 32)}, Tells (l.map some) got ↔ got = l
  | [], [] => ⟨fun _ => rfl, fun _ => trivial⟩
  | u :: l, v :: got => by
      show (∀ w, some u = some w → v = w) ∧ Tells (l.map some) got ↔ v :: got = u :: l
      rw [tells_some, List.cons.injEq]
      exact ⟨fun h => ⟨h.1 u rfl, h.2⟩, fun h => ⟨fun w hw => h.1.trans (Option.some.inj hw), h.2⟩⟩
  | [], _ :: _ => ⟨False.elim, fun h => absurd h (by simp)⟩
  | _ :: _, [] => ⟨False.elim, fun h => absurd h (by simp)⟩

section

variable {c : Fin 3 → Config} {mem : BitVec 5 → BitVec 16} {on : Fin 3 → Bool}

/-- A chip and a block that hold the same show the same on the pins. -/
theorem Agree.ports {st : ChipState} {b : Block} (h : Agree c mem on st b) : st.outputs = b.ports st.gpio := by
  unfold ChipState.outputs Block.ports
  rw [h.shared]

/-- The registers `i` hold what the synchronizer of the chip holds, `s1` and `s2`, of GPIO 0 to 7
and 15 to 19. -/
def Carries (g : GpioCfg) (s1 s2 : BitVec 20) (i : Inlet) : Prop :=
  i.sync1 &&& 0x000F80FF#32 = (s1 ^^^ g.inInv).setWidth 32 &&& 0x000F80FF#32 ∧ i.sync2 &&& 0x000F80FF#32 = (s2 ^^^ g.inInv).setWidth 32 &&& 0x000F80FF#32

/-- On GPIO 0 to 7 and 15 to 19 the levels are those of the pads, inverted where `g` says so. -/
theorem levelsAt_pads (g : GpioCfg) (o : ChipOut) (p : BitVec 20) : levelsAt g o p &&& 0x000F80FF#32 = (p ^^^ g.inInv).setWidth 32 &&& 0x000F80FF#32 := by
  have h : ∀ v : BitVec 7, v.setWidth 32 <<< 8 &&& 0x000F80FF#32 = 0 := by decide
  unfold levelsAt
  rw [BitVec.and_or_distrib_right, h, BitVec.and_assoc, BitVec.and_self]
  exact BitVec.or_zero

/-- After a clock, the registers `i` still hold what the synchronizer of the chip holds. -/
theorem Carries.clock {g : GpioCfg} {s1 s2 : BitVec 20} {i : Inlet} (h : Carries g s1 s2 i) (bypass : BitVec 32) (o : ChipOut) (p : BitVec 20) :
    Carries g p s1 (i.clock bypass (levelsAt g o p)) := ⟨levelsAt_pads g o p, h.1⟩

/-- After any number of clocks, the registers `i` still hold what the synchronizer of the chip
holds, and the environment is in the same state. -/
theorem Carries.arrive {g : GpioCfg} {bypass : BitVec 32} : ∀ (os : List ChipOut) (k : Nat) (x : BitVec 20 × BitVec 20 × Env) (i : Inlet), Carries g x.1 x.2.1 i →
    Carries g (beside os k x).1 (beside os k x).2.1 (Pio.arrive g bypass os k i x.2.2).1 ∧ (Pio.arrive g bypass os k i x.2.2).2 = (beside os k x).2.2
  | [], _, _, _, h => ⟨h, rfl⟩
  | o :: os, k, x, _, h => Carries.arrive os (k + 1) ((x.2.2.pads k o).1, x.1, (x.2.2.pads k o).2) _ (h.clock bypass o _)

/-- The machines of the chip see what `Block.sees` says. -/
theorem Agree.sees {st : ChipState} {b : Block} (h : Agree c mem on st b) {i : Inlet} (hi : Carries st.gpio st.sync1 st.sync2 i) :
    st.pinsView = b.sees i := by
  unfold ChipState.pinsView ChipState.padsSeen Block.sees
  rw [h.shared, hi.2]
  rfl

/-- An access of the host leaves the inversion registers alone, and a clock shifts the
synchronizer. -/
theorem step_rest (st : ChipState) (pads : BitVec 20) (bus : Option Bus) : (st.step pads (bus.map Bus.op)).1.gpio = st.gpio ∧
    (st.step pads (bus.map Bus.op)).1.sync1 = pads ∧ (st.step pads (bus.map Bus.op)).1.sync2 = st.sync1 := by
  have quiet : ∀ s : ChipState, (s.step pads none).1.gpio = s.gpio ∧ (s.step pads none).1.sync1 = pads ∧ (s.step pads none).1.sync2 = s.sync1 :=
    fun _ => ⟨rfl, rfl, rfl⟩
  have write : ∀ (r : BitVec 7) (v : Corollary.Word), (∀ s : ChipState, (s.hostWrite r v).gpio = s.gpio ∧ (s.hostWrite r v).sync1 = s.sync1) →
      (st.step pads (some (.write r v))).1.gpio = st.gpio ∧ (st.step pads (some (.write r v))).1.sync1 = pads ∧
        (st.step pads (some (.write r v))).1.sync2 = st.sync1 := by
    intro r v h
    rw [Corollary.Lanes.step_eq_clocks _ _ _ (by simp)]
    exact ⟨(h _).1, rfl, (h _).2⟩
  cases bus with
  | none => exact quiet st
  | some a =>
      cases a with
      | pop m =>
          obtain ⟨h1, h2, h3⟩ := quiet (st.hostRead (Corollary.Reg.rxf m)).2
          have h4 : (st.hostRead (Corollary.Reg.rxf m)).2.gpio = st.gpio ∧ (st.hostRead (Corollary.Reg.rxf m)).2.sync1 = st.sync1 := by
            rw [hostRead_rxf]; split <;> exact ⟨rfl, rfl⟩
          exact ⟨h1.trans h4.1, h2, h3.trans h4.2⟩
      | push m w =>
          refine write _ _ fun s => ?_
          rw [show s.hostWrite (Corollary.Reg.txf m) w = Corollary.Proofs.push s m w from rfl, Corollary.Lanes.push_eq]
          split <;> exact ⟨rfl, rfl⟩
      | force m w => refine write _ _ fun s => ?_; rw [write_instr]; exact ⟨rfl, rfl⟩
      | clearIrq mask => exact write _ _ fun s => ⟨rfl, rfl⟩
      | forceIrq mask => exact write _ _ fun s => ⟨rfl, rfl⟩

/-- In one clock, the chip follows a block that moves by `clock`: from states that hold the same to
states that hold the same. -/
def Follows (c : Fin 3 → Config) (mem : BitVec 5 → BitVec 16) (on : Fin 3 → Bool) (clock : BitVec 32 → Option Bus → Block → Option Block) : Prop :=
  ∀ {st : ChipState} {b b' : Block} (pads : BitVec 20) (bus : Option Bus), Agree c mem on st b → clock st.pinsView bus b = some b' →
    Agree c mem on (st.step pads (bus.map Bus.op)).1 b'

/-- The chip follows `calmClock`. -/
theorem follows_calm (hc : ∀ m, (c m).Fits) : Follows c mem on (calmClock c mem on) := by
  intro _ _ _ pads bus h hb; exact h.calmClock hc pads bus hb

/-- The chip follows `promptClock`. -/
theorem follows_prompt (hc : ∀ m, (c m).Fits) : Follows c mem on (promptClock c mem on) := by
  intro _ _ _ pads bus h hb; exact h.promptClock hc pads bus hb

/-- What the chip model returns to the host for an access. -/
def chipReads (st : ChipState) : Option Bus → List (BitVec 32)
  | some (.pop m) => [(st.hostRead (Corollary.Reg.rxf m)).1]
  | _ => []

/-- What the chip model returns to the host for the accesses `bus`, in the closed loop of `runL`. -/
def busReads : List (Option Bus) → Nat → ChipState → Env → List (BitVec 32)
  | [], _, _, _ => []
  | a :: bus, k, st, env =>
      chipReads st a ++ busReads bus (k + 1) (st.step (env.pads k st.outputs).1 (a.map Bus.op)).1 (env.pads k st.outputs).2

/-- The chip returns the words that the block gives. -/
theorem Agree.reads {st : ChipState} {b : Block} (h : Agree c mem on st b) (a : Option Bus) : Tells (b.reads a) (chipReads st a) := by
  cases a with
  | none => trivial
  | some a =>
      cases a with
      | pop m =>
          refine ⟨fun u hu => ?_, trivial⟩
          rw [← (h.machine m).regs.fields.2.2.2.2] at hu
          have he : (st.sm m).rx.isEmpty = false := by
            unfold Corollary.Fifo.isEmpty
            cases hd : (st.sm m).rx.data with
            | nil => rw [hd] at hu; exact absurd hu (by simp)
            | cons => rfl
          rw [Rtl.Chip.hostRead_rxf st m m.isLt, he]
          show (st.sm m).rx.data.headD 0 = u
          rw [List.headD_eq_head?_getD, hu]; rfl
      | _ => trivial

/-- **In the closed loop the chip model does what the block does.** From states that hold the same,
the chip model shows the same pins to `env` on every clock as a block that it follows and that gets
the levels as the chip does, returns the same words to the host, and leaves `env` in the same
state. -/
theorem board_eq {bypass : BitVec 32} {clock : BitVec 32 → Option Bus → Block → Option Block} (hk : Follows c mem on clock) : ∀ (bus : List (Option Bus))
    (k : Nat) {st : ChipState} {i : Inlet} {b : Block} {env : Env} {r : Trace},
    Agree c mem on st b → Carries st.gpio st.sync1 st.sync2 i → board st.gpio bypass (asChip clock) bus k i b env = some r →
    let l := runL (bus.map (·.map Bus.op)) k st env
    l.1 = r.pins ∧ Agree c mem on l.2.1 r.block ∧ l.2.2 = r.env ∧ Tells r.words (busReads bus k st env)
  | [], _, _, _, _, _, _, h, _, hb => by
      obtain rfl := Option.some.inj hb
      exact ⟨rfl, h, rfl, trivial⟩
  | a :: bus, k, st, i, b, env, r, h, hi, hb => by
      obtain ⟨b1, h1, hb⟩ := Option.bind_eq_some_iff.mp hb
      obtain ⟨r1, h2, rfl⟩ := Option.map_eq_some_iff.mp hb
      have h1 : clock (b.sees i) a b = some b1 := h1
      rw [← h.sees hi] at h1
      rw [← h.ports] at h2
      obtain ⟨g1, g2, g3⟩ := step_rest st (env.pads k st.outputs).1 a
      have h4 := hk (env.pads k st.outputs).1 a h h1
      obtain ⟨i1, i2, i3, i4⟩ := board_eq (bypass := bypass) hk bus (k + 1) h4 (by rw [g1, g2, g3]; exact hi.clock bypass st.outputs _) (by rw [g1]; exact h2)
      refine ⟨?_, i2, i3, (h.reads a).append i4⟩
      show st.outputs :: _ = b.ports st.gpio :: r1.pins
      rw [h.ports] at i1 ⊢
      exact congrArg (_ :: ·) i1

/-- What the block does in the clocks in which it is `steady`, it does with either way in. -/
theorem board_steady {g : GpioCfg} {bypass : BitVec 32} {clock : BitVec 32 → Option Bus → Block → Option Block} (hk : Looks c mem on clock) :
    ∀ (bus : List (Option Bus)) (k : Nat) {i : Inlet} {b : Block} {env : Env} {r : Trace}, board g bypass (steady c mem on clock) bus k i b env = some r →
      board g bypass (asRp2040 clock) bus k i b env = some r ∧ board g bypass (asChip clock) bus k i b env = some r
  | [], _, _, _, _, _, h => ⟨h, h⟩
  | a :: bus, k, i, b, env, r, h => by
      obtain ⟨b1, h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨r1, h2, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨i1, i2⟩ := board_steady hk bus (k + 1) h2
      unfold steady at h1
      split at h1
      · rename_i hs
        have h3 : clock (b.sees i) a b = some b1 := (hk a hs).symm.trans h1
        constructor
        · show (clock i.seen a b).bind _ = _
          rw [h1, Option.bind_some, i1]; rfl
        · show (clock (b.sees i) a b).bind _ = _
          rw [h3, Option.bind_some, i2]; rfl
      · exact absurd h1 (by simp)

/-- The datasheet says what a program that is `Manual` does on every clock, whatever the environment
does and whatever levels `v` the machines see. A block that moves in another `way` does so too, if
that is the same as long as nothing waits in the instruction latches. -/
theorem board_manual (hc : Manual c mem on) (g : GpioCfg) (bypass : BitVec 32) {v : Inlet → Block → BitVec 32} {way : Inlet → Option Bus → Block → Option Block}
    (hw : ∀ i a b, (∀ m, (b.get m).s.Fetches) → way i a b = Block.clock c mem on (v i b) a b) : ∀ (bus : List (Option Bus)) (k : Nat)
    (i : Inlet) {b : Block} (env : Env), (∀ m, (b.get m).s.Fetches) → (∀ m w, some (.force m w) ∉ bus) →
    ∃ r, board g bypass way bus k i b env = some r ∧ board g bypass (fun i a b => Block.clock c mem on (v i b) a b) bus k i b env = some r
  | [], _, _, b, env, _, _ => ⟨_, rfl, rfl⟩
  | a :: bus, k, i, b, env, hf, nf => by
      obtain ⟨b1, h1, h2⟩ := hc.clock_some hf (v i b) a (fun m w he => nf m w (by rw [he]; exact List.mem_cons_self))
      obtain ⟨r, h4, h5⟩ := board_manual hc g bypass hw bus (k + 1) (i.clock bypass (levelsAt g (b.ports g) (env.pads k (b.ports g)).1))
        (env.pads k (b.ports g)).2 h2 (fun m w he => nf m w (List.mem_cons_of_mem _ he))
      refine ⟨⟨b.ports g :: r.pins, b.reads a ++ r.words, r.block, r.env⟩, ?_, ?_⟩
      · show (way i a b).bind _ = _
        rw [hw i a b hf, h1, Option.bind_some, h4]; rfl
      · show (Block.clock c mem on (v i b) a b).bind _ = _
        rw [h1, Option.bind_some, h5]; rfl

/-- A program that is `Manual` passes the check of `calmClock` on every clock. -/
theorem Manual.calmClock (hc : Manual c mem on) {b : Block} (hf : ∀ m, (b.get m).s.Fetches) (gpio : BitVec 32) (a : Option Bus) :
    Pio.calmClock c mem on gpio a b = Block.clock c mem on gpio a b := by
  have room : Bus.leavesRoom c b a = true := by
    cases a with
    | none => rfl
    | some x =>
        cases x with
        | push m w => show (!(c m).autopull || _) = true; rw [(hc.off m).2]; rfl
        | _ => rfl
  unfold Pio.calmClock
  rw [ite_eq_left ⟨hc.calm (Block.get_served hf a) _, room⟩]

/-- The pins of `D` keep their directions on every clock, if no word of the program sets one of
them. -/
theorem board_turns (hc : Manual c mem on) {g : GpioCfg} {bypass : BitVec 32} {v : Inlet → Block → BitVec 32} {D : BitVec 8}
    (ht : ∀ m a, turnedBy (c m) (mem a) &&& D.setWidth 32 = 0) : ∀ (bus : List (Option Bus)) (k : Nat) {i : Inlet} {b : Block} {env : Env} {r : Trace},
    (∀ m, (b.get m).s.Fetches) → (∀ m w, some (.force m w) ∉ bus) → (b.ports g).uioOe &&& D = 0 →
    board g bypass (fun i a b => Block.clock c mem on (v i b) a b) bus k i b env = some r → ∀ o ∈ r.pins, o.uioOe &&& D = 0
  | [], _, _, _, _, _, _, _, _, h => by
      obtain rfl := Option.some.inj h
      exact fun _ h => absurd h List.not_mem_nil
  | a :: bus, k, i, b, env, r, hf, nf, h0, h => by
      obtain ⟨b1, h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨r1, h2, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨b2, h3, h4⟩ := hc.clock_some hf (v i b) a (fun m w he => nf m w (by rw [he]; exact List.mem_cons_self))
      obtain rfl : b2 = b1 := Option.some.inj (h3.symm.trans h1)
      have h5 := Block.clock_turns h1 (fun m => (hf m).1) ht
      have h6 : (b2.ports g).uioOe &&& D = 0 := by
        rw [← h0]
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        have := congrArg (·.getLsbD j) h5
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, show j < 32 by omega, decide_true, Bool.true_and] at this
        simp only [Block.ports, BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, Nat.zero_add]
        revert this
        cases b2.dir.getLsbD j <;> cases b.dir.getLsbD j <;> cases D.getLsbD j <;> simp
      intro o ho
      rcases List.mem_cons.mp ho with rfl | ho
      · exact h0
      · exact board_turns hc ht bus (k + 1) h4 (fun m w he => nf m w (List.mem_cons_of_mem _ he)) h6 h2 o ho

/-! ## Programs that look only at inputs -/

/-- GPIO 15 to 31, which the chip never drives, and those of GPIO 0 to 7 that are in `D`. -/
def inputs (D : BitVec 8) : BitVec 32 := D.setWidth 32 ||| 0xFFFF8000#32

/-- `asRp2040` in the clocks in which no machine looks at a GPIO outside the mask `M`, and `none`
elsewhere. -/
def within (c : Fin 3 → Config) (mem : BitVec 5 → BitVec 16) (on : Fin 3 → Bool) (M : BitVec 32) (clock : BitVec 32 → Option Bus → Block → Option Block)
    (i : Inlet) (bus : Option Bus) (b : Block) : Option Block := if b.gpios c mem on &&& ~~~M = 0 then clock i.seen bus b else none

/-- GPIO `k` is in `inputs D` if it is in `D` or if `k` is at least 15. -/
theorem getLsbD_inputs (D : BitVec 8) {k : Nat} (hk : k < 32) : (inputs D).getLsbD k = (D.getLsbD k || decide (15 ≤ k)) := by
  have h : ∀ k : Fin 32, (0xFFFF8000#32).getLsbD k = decide (15 ≤ (k : Nat)) := by decide
  rw [inputs, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, h ⟨k, hk⟩, decide_eq_true hk, Bool.true_and]

/-- Pins that nothing drives but the stimulus have its levels. -/
theorem levelsAt_inputs (g : GpioCfg) (s : List (Nat × BitVec 20)) (k : Nat) {D : BitVec 8} {o : ChipOut} (h : o.uioOe &&& D = 0) :
    levelsAt g o (Env.pads (.stimulus s) k o).1 &&& inputs D =
      (Corollary.Lanes.extAt s k ^^^ g.inInv).setWidth 32 &&& 0x000F80FF#32 &&& inputs D := by
  have mask : ∀ k : Fin 32, (0x000F80FF#32).getLsbD k = decide ((k : Nat) < 8 ∨ 15 ≤ (k : Nat) ∧ (k : Nat) < 20) := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and, getLsbD_inputs D hi]
  cases hD : (D.getLsbD i || decide (15 ≤ i)) with
  | false => rw [Bool.and_false, Bool.and_false]
  | true =>
      rw [Bool.and_true, Bool.and_true]
      have h8 : D.getLsbD i = true → i < 8 := fun h => Decidable.byContradiction fun h' => by
        rw [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt h')] at h; exact Bool.false_ne_true h
      have hin : i < 8 ∨ 15 ≤ i := by
        rcases Bool.or_eq_true_iff.mp hD with h | h
        · exact .inl (h8 h)
        · exact .inr (of_decide_eq_true h)
      have hoe : i < 8 → o.uioOe.getLsbD i = false := fun h' => by
        have h1 : D.getLsbD i = true := by
          rcases Bool.or_eq_true_iff.mp hD with h | h
          · exact h
          · exact absurd (of_decide_eq_true h) (by omega)
        have := congrArg (·.getLsbD i) h
        simp only [BitVec.getLsbD_and, h1, Bool.and_true, BitVec.ofNat_eq_ofNat, BitVec.getLsbD_zero] at this
        exact this
      have hout : (o.uoOut.setWidth 32 <<< 8).getLsbD i = false := by
        rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
        rcases hin with h | h
        · rw [decide_eq_true h]; simp
        · rw [BitVec.getLsbD_of_ge o.uoOut _ (by omega)]; simp
      have hm : (0x000F80FF#32).getLsbD i = decide (i < 8 ∨ 15 ≤ i ∧ i < 20) := mask ⟨i, hi⟩
      unfold levelsAt
      rw [BitVec.getLsbD_or, hout, Bool.or_false, BitVec.getLsbD_and, BitVec.getLsbD_and, hm]
      by_cases h20 : i < 20
      · congr 1
        rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, BitVec.getLsbD_xor]
        congr 2
        refine (Corollary.Lanes.getLsbD_pads (fun p => (if p < 8 ∧ o.uioOe.getLsbD p = true then o.uioOut.getLsbD p
          else if p ≥ 8 ∧ p < 15 then o.uoOut.getLsbD (p - 8) else (Corollary.Lanes.extAt s k).getLsbD p) = true) h20).trans ?_
        rw [ite_eq_right (fun h => by rw [hoe h.1] at h; exact Bool.false_ne_true h.2), ite_eq_right (by omega)]
        simp
      · rw [decide_eq_false (by omega), Bool.and_false, Bool.and_false]

/-- In clock `k`, the registers `i'` of an RP2040 whose inputs change one clock earlier than those
of the chip are where the registers `i` of the chip are, as far as the pins of `inputs D` go. -/
structure Ahead (g : GpioCfg) (s : List (Nat × BitVec 20)) (D : BitVec 8) (k : Nat) (i' i : Inlet) : Prop where
  seen : i'.seen &&& inputs D = i.sync2 &&& 0x000F80FF#32 &&& inputs D
  sync2 : i'.sync2 &&& inputs D = i.sync1 &&& 0x000F80FF#32 &&& inputs D
  sync1 : i'.sync1 &&& inputs D = (Corollary.Lanes.extAt s k ^^^ g.inInv).setWidth 32 &&& 0x000F80FF#32 &&& inputs D

section

variable {g : GpioCfg} {bypass : BitVec 32} {s : List (Nat × BitVec 20)} {D : BitVec 8}

/-- On `inputs D` the levels at the GPIOs are among those that the chip has. -/
theorem levelsAt_chip {o : ChipOut} (h : o.uioOe &&& D = 0) (k : Nat) :
    levelsAt g o (Env.pads (.stimulus s) k o).1 &&& 0x000F80FF#32 &&& inputs D =
      (Corollary.Lanes.extAt s k ^^^ g.inInv).setWidth 32 &&& 0x000F80FF#32 &&& inputs D := by
  rw [BitVec.and_assoc, BitVec.and_comm 0x000F80FF#32, ← BitVec.and_assoc, levelsAt_inputs g s k h]
  rw [BitVec.and_assoc _ (inputs D), BitVec.and_comm (inputs D), ← BitVec.and_assoc, BitVec.and_assoc _ 0x000F80FF#32 0x000F80FF#32, BitVec.and_self]

/-- With the stimulus one clock earlier, the pins of `inputs D` have in clock `k` the levels that
the stimulus has in clock `k + 1`, inverted where `g` says so. -/
theorem levelsAt_earlier {o : ChipOut} (h : o.uioOe &&& D = 0) (k : Nat) :
    levelsAt g o ((Rtl.Chip.later 1 (.stimulus s)).pads k o).1 &&& inputs D =
      (Corollary.Lanes.extAt s (k + 1) ^^^ g.inInv).setWidth 32 &&& 0x000F80FF#32 &&& inputs D := by
  rw [Rtl.Chip.pads_later, Nat.add_comm 1 k]
  exact levelsAt_inputs g s (k + 1) h

/-- After a clock, the registers `i'` are still one clock ahead of the registers `i`. -/
theorem Ahead.clock (h0 : bypass &&& inputs D = 0) {k : Nat} {i' i : Inlet} (h : Ahead g s D k i' i) {o : ChipOut} (ho : o.uioOe &&& D = 0) :
    Ahead g s D (k + 1) (i'.clock bypass (levelsAt g o ((Rtl.Chip.later 1 (.stimulus s)).pads k o).1))
      (i.clock bypass (levelsAt g o (Env.pads (.stimulus s) k o).1)) where
  seen := (put_off h0).trans h.sync2
  sync2 := h.sync1.trans (levelsAt_chip ho k).symm
  sync1 := levelsAt_earlier ho k

/-- For two stretches of clocks, `arrive` does the first one, and then the second from where it
ended. -/
theorem arrive_append (a : List ChipOut) : ∀ (b : List ChipOut) (k : Nat) (i : Inlet) (env : Env),
    arrive g bypass (a ++ b) k i env = arrive g bypass b (k + a.length) (arrive g bypass a k i env).1 (arrive g bypass a k i env).2 := by
  induction a with
  | nil => intro b k i env; rfl
  | cons o a ih =>
      intro b k i env
      rw [List.cons_append, arrive, ih, arrive, List.length_cons, show k + 1 + a.length = k + (a.length + 1) by omega]

/-- A stimulus is still the same one after any number of clocks. -/
theorem arrive_stimulus (s : List (Nat × BitVec 20)) : ∀ (os : List ChipOut) (k : Nat) (i : Inlet), (arrive g bypass os k i (.stimulus s)).2 = .stimulus s
  | [], _, _ => rfl
  | _ :: os, k, _ => arrive_stimulus s os (k + 1) _

/-- Three clocks after reset it does not matter any more how the registers began. -/
theorem ahead_arrive (h0 : bypass &&& inputs D = 0) {os : List ChipOut} (h3 : 3 ≤ os.length) (ho : ∀ o ∈ os, o.uioOe &&& D = 0) (i' i : Inlet) :
    Ahead g s D os.length (arrive g bypass os 0 i' (Rtl.Chip.later 1 (.stimulus s))).1 (arrive g bypass os 0 i (.stimulus s)).1 := by
  obtain ⟨a, x, y, z, rfl⟩ : ∃ a x y z, os = a ++ [x, y, z] := by
    have h1 : (os.drop (os.length - 3)).length = 3 := by rw [List.length_drop]; omega
    match h2 : os.drop (os.length - 3), h1 with
    | [x, y, z], _ => exact ⟨os.take (os.length - 3), x, y, z, by rw [← h2, List.take_append_drop]⟩
  have hx := ho x (by simp)
  have hy := ho y (by simp)
  have hz := ho z (by simp)
  have e : Rtl.Chip.later 1 (.stimulus s) = .stimulus (s.map fun x => (x.1 - 1, x.2)) := rfl
  rw [arrive_append, arrive_append, List.length_append, show a.length + [x, y, z].length = a.length + 3 from rfl, Nat.zero_add]
  conv => arg 5; rw [e, arrive_stimulus, ← e]
  conv => arg 6; rw [arrive_stimulus]
  exact ⟨(put_off h0).trans ((levelsAt_earlier hx _).trans (levelsAt_chip hy _).symm), (levelsAt_earlier hy _).trans (levelsAt_chip hz _).symm,
    levelsAt_earlier hz _⟩

/-- **Inputs one clock earlier.** Two blocks in a closed loop with a stimulus. The one is an RP2040,
looks only at pins that it never drives, and its stimulus is one clock earlier. The other gets the
levels as the chip does. They do the same on every clock. -/
theorem board_inputs {clock : BitVec 32 → Option Bus → Block → Option Block} (hk : Looks c mem on clock) (h0 : bypass &&& inputs D = 0) :
    ∀ (bus : List (Option Bus)) (k : Nat) {i' i : Inlet} {b : Block} {r : Trace}, Ahead g s D k i' i →
      board g bypass (within c mem on (inputs D) clock) bus k i' b (Rtl.Chip.later 1 (.stimulus s)) = some r → (∀ o ∈ r.pins, o.uioOe &&& D = 0) →
      board g bypass (asRp2040 clock) bus k i' b (Rtl.Chip.later 1 (.stimulus s)) = some r ∧
        board g bypass (asChip clock) bus k i b (.stimulus s) = some { r with env := .stimulus s }
  | [], _, _, _, _, _, _, h, _ => by
      obtain rfl := Option.some.inj h
      exact ⟨rfl, rfl⟩
  | a :: bus, k, i', i, b, r, hi, h, ho => by
      obtain ⟨b1, h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨r1, h2, rfl⟩ := Option.map_eq_some_iff.mp h
      have hb : (b.ports g).uioOe &&& D = 0 := ho _ List.mem_cons_self
      obtain ⟨i1, i2⟩ := board_inputs hk h0 bus (k + 1) (hi.clock h0 hb) h2 fun o hm => ho o (List.mem_cons_of_mem _ hm)
      unfold within at h1
      split at h1
      · rename_i hs
        have h7 : ∀ D : BitVec 8, 0x00007F00#32 &&& inputs D = 0#32 := by decide +kernel
        have hv : b.gpios c mem on &&& (i'.seen ^^^ b.sees i) = 0 := by
          have e : b.sees i &&& inputs D = i'.seen &&& inputs D := by
            rw [hi.seen, Block.sees, BitVec.and_or_distrib_right, BitVec.and_assoc b.out, h7, BitVec.and_zero, BitVec.or_zero]
          apply BitVec.eq_of_getLsbD_eq; intro j hj
          have e := congrArg (·.getLsbD j) e
          have hs := congrArg (·.getLsbD j) hs
          simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not, hj, decide_true, Bool.true_and, BitVec.ofNat_eq_ofNat, BitVec.getLsbD_zero] at e hs ⊢
          revert e hs
          cases (b.gpios c mem on).getLsbD j <;> cases (inputs D).getLsbD j <;> cases (b.sees i).getLsbD j <;> cases i'.seen.getLsbD j <;> decide
        have h3 : clock (b.sees i) a b = some b1 := (hk a hv).symm.trans h1
        constructor
        · show (clock i'.seen a b).bind _ = _
          rw [h1, Option.bind_some]; exact congrArg (Option.map _) i1
        · show (clock (b.sees i) a b).bind _ = _
          rw [h3, Option.bind_some]; exact congrArg (Option.map _) i2
      · exact absurd h1 (by simp)

end

end

/-! ## Loading any program -/

/-- The register writes that load the program memory, the configurations and the start addresses. -/
def loadAll (c : Fin 3 → Config) (mem : BitVec 5 → BitVec 16) (pc : Fin 3 → BitVec 5) : List (BitVec 7 × Corollary.Word) :=
  (List.finRange 32).map (fun a : Fin 32 => (Corollary.Reg.imem a, (mem (.ofFin a)).setWidth 32)) ++ (List.finRange 3).flatMap fun m : Fin 3 =>
    [(Corollary.Reg.smClkdiv m, Corollary.clkdivToWord (c m).chip.clkdiv), (Corollary.Reg.smExecCtrl m, (c m).chip.exec.toWord),
      (Corollary.Reg.smShiftCtrl m, (c m).chip.shift.toWord), (Corollary.Reg.smPinCtrl m, (c m).chip.pins.toWord), (Corollary.Reg.smAddr m, (pc m).setWidth 32)]

/-- The machines `on` as the low bits of the control register. -/
def mask (on : Fin 3 → Bool) : Nat := (on 0).toNat + 2 * (on 1).toNat + 4 * (on 2).toNat

/-- The write that switches on the machines `on`. -/
def switchOn (on : Fin 3 → Bool) : BitVec 7 × Corollary.Word := (Corollary.Reg.ctrl, BitVec.ofNat 32 (mask on))

/-- A write to the program memory changes the word at this address and nothing else. -/
theorem write_imem (st : ChipState) (a : Fin 32) (w : BitVec 16) :
    st.hostWrite (Corollary.Reg.imem a) (w.setWidth 32) = { st with imem := st.imem.setIfInBounds a w } := by
  have hw : (w.setWidth 32).extractLsb' 0 16 = w := by rw [extract_zero, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
  have ha : ∀ a : Fin 32, Corollary.Reg.imem a ≠ Corollary.Reg.ctrl ∧ Corollary.Reg.imem a ≠ Corollary.Reg.fdebug ∧ Corollary.Reg.imem a ≠ Corollary.Reg.irq ∧
      Corollary.Reg.imem a ≠ Corollary.Reg.irqForce ∧ Corollary.Reg.imem a ≠ Corollary.Reg.gpioOeInv ∧ Corollary.Reg.imem a ≠ Corollary.Reg.gpioOutInv ∧
      Corollary.Reg.imem a ≠ Corollary.Reg.gpioInInv ∧ ¬ ((Corollary.Reg.imem a).toNat ≥ 0x10 ∧ (Corollary.Reg.imem a).toNat < 0x14) ∧
      ((Corollary.Reg.imem a).toNat ≥ 0x40 ∧ (Corollary.Reg.imem a).toNat < 0x60) ∧ (Corollary.Reg.imem a).toNat - 0x40 = a := by decide +kernel
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := ha a
  unfold ChipState.hostWrite
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7, ite_eq_right h8,
    ite_eq_left h9, h10, hw]

/-- What writes to the configuration registers and to the start address do. -/
theorem write_config (st : ChipState) (m : Fin 3) :
    (∀ d, st.hostWrite (Corollary.Reg.smClkdiv m) (Corollary.clkdivToWord d) = st.setCfg m { st.cfg m with clkdiv := d }) ∧
    (∀ e : Corollary.ExecCtrl, st.hostWrite (Corollary.Reg.smExecCtrl m) e.toWord = st.setCfg m { st.cfg m with exec := e }) ∧
    (∀ s : Corollary.ShiftCtrl, st.hostWrite (Corollary.Reg.smShiftCtrl m) s.toWord = st.setCfg m { st.cfg m with shift := s }) ∧
    (∀ p : Corollary.PinCtrl, st.hostWrite (Corollary.Reg.smPinCtrl m) p.toWord = st.setCfg m { st.cfg m with pins := p }) ∧
    (∀ p : BitVec 5, st.hostWrite (Corollary.Reg.smAddr m) (p.setWidth 32) = st.setSM m { st.sm m with pc := p }) := by
  have hp : ∀ p : BitVec 5, (p.setWidth 32).extractLsb' 0 5 = p := by decide
  have k1 : ∀ v, st.hostWrite (Corollary.Reg.smClkdiv m) v = st.setCfg m { st.cfg m with clkdiv := Corollary.clkdivOfWord v } := by
    intro v; match m with | 0 | 1 | 2 => rfl
  have k2 : ∀ v, st.hostWrite (Corollary.Reg.smExecCtrl m) v = st.setCfg m { st.cfg m with exec := Corollary.ExecCtrl.ofWord v } := by
    intro v; match m with | 0 | 1 | 2 => rfl
  have k3 : ∀ v, st.hostWrite (Corollary.Reg.smShiftCtrl m) v = st.setCfg m { st.cfg m with shift := Corollary.ShiftCtrl.ofWord v } := by
    intro v; match m with | 0 | 1 | 2 => rfl
  have k4 : ∀ v, st.hostWrite (Corollary.Reg.smPinCtrl m) v = st.setCfg m { st.cfg m with pins := Corollary.PinCtrl.ofWord v } := by
    intro v; match m with | 0 | 1 | 2 => rfl
  have k5 : ∀ v, st.hostWrite (Corollary.Reg.smAddr m) v = st.setSM m { st.sm m with pc := v.extractLsb' 0 5 } := by
    intro v; match m with | 0 | 1 | 2 => rfl
  exact ⟨fun d => by rw [k1, Corollary.clkdivOfWord_toWord], fun e => by rw [k2, Corollary.ExecCtrl.ofWord_toWord],
    fun s => by rw [k3, Corollary.ShiftCtrl.ofWord_toWord], fun p => by rw [k4, Corollary.PinCtrl.ofWord_toWord], fun p => by rw [k5, hp]⟩

/-- The register writes that put the words `q` into the TX FIFOs. -/
def queue (q : Fin 3 → List (BitVec 32)) : List (BitVec 7 × Corollary.Word) := (List.finRange 3).flatMap fun m : Fin 3 => txW m (q m)

/-- Writes one after the other. -/
def writes (ws : List (BitVec 7 × Corollary.Word)) (st : ChipState) : ChipState := ws.foldl (fun st w => st.hostWrite w.1 w.2) st

/-- To write the list `a ++ b` is to write `a` and then `b`. -/
theorem writes_append (a b : List (BitVec 7 × Corollary.Word)) (st : ChipState) : writes (a ++ b) st = writes b (writes a st) := List.foldl_append

/-- A list that is made of one for each machine is those of machines 0, 1 and 2 in a row. -/
theorem flatMap_three {α : Type} (f : Fin 3 → List α) : (List.finRange 3).flatMap f = f 0 ++ (f 1 ++ (f 2 ++ [])) := rfl

/-- If a machine is replaced twice, the second one counts. -/
theorem setSM_setSM (st : ChipState) (m : Nat) (x y : Corollary.SMState) : (st.setSM m x).setSM m y = st.setSM m y := by
  simp [ChipState.setSM, Array.setIfInBounds_setIfInBounds]

/-- One write for every place fills an array. -/
theorem foldl_set {α : Type} {n : Nat} (f : Fin n → α) {a : Array α} (h : a.size = n) :
    (List.finRange n).foldl (fun m (i : Fin n) => m.setIfInBounds i (f i)) a = Array.ofFn f := by
  have size : ∀ (l : List (Fin n)) (a : Array α), (l.foldl (fun m (i : Fin n) => m.setIfInBounds i (f i)) a).size = a.size := by
    intro l
    induction l with
    | nil => intro a; rfl
    | cons i l ih => intro a; rw [List.foldl_cons, ih, Array.size_setIfInBounds]
  have get : ∀ (l : List (Fin n)) (a : Array α) (j : Fin n), a.size = n →
      (l.foldl (fun m (i : Fin n) => m.setIfInBounds i (f i)) a)[(j : Nat)]? = if j ∈ l then some (f j) else a[(j : Nat)]? := by
    intro l
    induction l with
    | nil => intro a j _; simp
    | cons i l ih =>
        intro a j ha
        rw [List.foldl_cons, ih _ j (by rw [Array.size_setIfInBounds, ha]), Array.getElem?_setIfInBounds]
        by_cases h1 : j ∈ l
        · rw [ite_eq_left h1, ite_eq_left (List.mem_cons_of_mem _ h1)]
        · by_cases h2 : i = j
          · subst h2
            rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_left (by rw [ha]; exact i.isLt), ite_eq_left List.mem_cons_self]
          · rw [ite_eq_right h1, ite_eq_right (fun h => h2 (Fin.ext h)),
              ite_eq_right (fun h => (List.mem_cons.mp h).elim (fun h => h2 h.symm) h1)]
  apply Array.ext
  · rw [size, h, Array.size_ofFn]
  · intro i h1 h2
    have hi : i < n := by rwa [Array.size_ofFn] at h2
    have := get (List.finRange n) a ⟨i, hi⟩ h
    rw [ite_eq_left (List.mem_finRange _)] at this
    rw [Array.getElem_ofFn]
    exact Option.some.inj ((Array.getElem?_eq_getElem h1).symm.trans this)

/-- **What the load leaves.** From reset, the writes of `loadAll` lead to `start`, with every
machine off and no words in the FIFOs. -/
theorem writes_loadAll (c : Fin 3 → Config) (mem : BitVec 5 → BitVec 16) (pc : Fin 3 → BitVec 5) :
    writes (loadAll c mem pc) {} = start c mem (fun _ => false) pc fun _ => [] := by
  have fill : ∀ (l : List (Fin 32)) (st : ChipState), writes (l.map fun a : Fin 32 => (Corollary.Reg.imem a, (mem (.ofFin a)).setWidth 32)) st =
      { st with imem := l.foldl (fun m (a : Fin 32) => m.setIfInBounds a (mem (.ofFin a))) st.imem } := by
    intro l
    induction l with
    | nil => intro st; rfl
    | cons a l ih =>
        intro st
        show writes _ (st.hostWrite (Corollary.Reg.imem a) ((mem (.ofFin a)).setWidth 32)) = _
        rw [write_imem, ih]; rfl
  have words : (List.finRange 32).foldl (fun m (a : Fin 32) => m.setIfInBounds a (mem (.ofFin a))) (Array.replicate 32 0) =
      Array.ofFn fun a : Fin 32 => mem (.ofFin a) := foldl_set _ rfl
  have one : ∀ (m : Fin 3) (st : ChipState), st.cfgs.size = 3 → writes [(Corollary.Reg.smClkdiv m, Corollary.clkdivToWord (c m).chip.clkdiv),
      (Corollary.Reg.smExecCtrl m, (c m).chip.exec.toWord), (Corollary.Reg.smShiftCtrl m, (c m).chip.shift.toWord),
      (Corollary.Reg.smPinCtrl m, (c m).chip.pins.toWord), (Corollary.Reg.smAddr m, (pc m).setWidth 32)] st =
        (st.setCfg m { (c m).chip with crcPoly := (st.cfg m).crcPoly }).setSM m { st.sm m with pc := pc m } := by
    intro m st hs
    have hm : (m : Nat) < st.cfgs.size := by rw [hs]; exact m.isLt
    have same : ∀ x, (st.setCfg m x).cfg m = x := fun x => by simp [ChipState.setCfg, ChipState.cfg, Array.getD, hm]
    have twice : ∀ x y, (st.setCfg m x).setCfg m y = st.setCfg m y := fun x y => by
      simp [ChipState.setCfg, Array.setIfInBounds_setIfInBounds]
    simp only [writes, List.foldl_cons, List.foldl_nil]
    rw [(write_config _ m).1, (write_config _ m).2.1, same, twice, (write_config _ m).2.2.1, same, twice, (write_config _ m).2.2.2.1, same, twice,
      (write_config _ m).2.2.2.2]
    rfl
  unfold loadAll
  rw [writes_append, fill, flatMap_three, writes_append, one 0 _ (by rfl), writes_append,
    one 1 _ (by simp [ChipState.setCfg, ChipState.setSM, Corollary.numSM]), writes_append,
    one 2 _ (by simp [ChipState.setCfg, ChipState.setSM, Corollary.numSM])]
  have words' : (List.finRange 32).foldl (fun m (a : Fin 32) => m.setIfInBounds a (mem (.ofFin a))) ({} : ChipState).imem = _ := words
  rw [words']
  rfl

/-- Words written to the TX FIFO of machine `m`, no more than it has places for. -/
theorem writes_txW (m : Fin 3) : ∀ (ws : List (BitVec 32)) {st : ChipState}, st.sms.size = 3 → (st.sm m).tx.data.length + ws.length ≤ 4 →
    writes (txW m ws) st = st.setSM m { st.sm m with tx := ⟨(st.sm m).tx.data ++ ws⟩ }
  | [], st, h, _ => by
      rw [List.append_nil]
      exact (Corollary.Lanes.setSM_same st m (by rw [h]; exact m.isLt)).symm
  | w :: ws, st, h, hl => by
      rw [List.length_cons] at hl
      have hf : ¬ (st.sm m).tx.isFull = true := fun hf => (full_iff _).mp hf (by omega)
      have h1 : st.hostWrite (Corollary.Reg.txf m) w = st.setSM m { st.sm m with tx := (st.sm m).tx.push w } := by
        show Corollary.Proofs.push st m w = _
        rw [Corollary.Lanes.push_eq, ite_eq_right hf]
      have h2 : (st.setSM m { st.sm m with tx := (st.sm m).tx.push w }).sm m = { st.sm m with tx := (st.sm m).tx.push w } := by
        rw [sm_setSM (by rw [h]; exact m.isLt), ite_eq_left rfl]
      have h3 : ((st.sm m).tx.push w).data = (st.sm m).tx.data ++ [w] := rfl
      show writes (txW m ws) (st.hostWrite (Corollary.Reg.txf m) w) = _
      rw [h1, writes_txW m ws (by simp [ChipState.setSM, h])
          (by rw [h2]; dsimp only; rw [h3, List.length_append]; simp only [List.length_cons, List.length_nil]; omega),
        h2, setSM_setSM, h3, List.append_assoc]
      rfl

/-- **What the queued words leave.** The writes of `queue`, up to four words for every machine, lead
from `start` with empty TX FIFOs to `start` with these words in them. -/
theorem writes_queue (c : Fin 3 → Config) (mem : BitVec 5 → BitVec 16) (on : Fin 3 → Bool) (pc : Fin 3 → BitVec 5) {q : Fin 3 → List (BitVec 32)}
    (hq : ∀ m, (q m).length ≤ 4) : writes (queue q) (start c mem on pc fun _ => []) = start c mem on pc q := by
  have room : ∀ m, ([] : List (BitVec 32)).length + (q m).length ≤ 4 := fun m => by rw [List.length_nil, Nat.zero_add]; exact hq m
  unfold queue
  rw [flatMap_three, writes_append, writes_txW 0 (q 0) (by rfl) (by exact room 0), writes_append,
    writes_txW 1 (q 1) (by rfl) (by exact room 1), writes_append, writes_txW 2 (q 2) (by rfl) (by exact room 2)]
  rfl

/-- Writes that leave every machine off and the pins as they are, sent over SPI. -/
theorem writes_blind : ∀ (ws : List (BitVec 7 × Corollary.Word)) {st : ChipState}, (∀ w ∈ ws, ∀ st : ChipState, atRest st = true →
      atRest (st.hostWrite w.1 w.2) = true ∧ (st.hostWrite w.1 w.2).outputs = st.outputs) → atRest st = true →
    atRest (writes ws st) = true ∧ (writes ws st).outputs = st.outputs ∧
      Blind (sessionOps ws) st (List.replicate (326 * ws.length) st.outputs) (writes ws st)
  | [], st, _, h => ⟨h, rfl, .nil st⟩
  | w :: ws, st, hw, h => by
      obtain ⟨h1, h2⟩ := hw w List.mem_cons_self st h
      obtain ⟨a1, a2, a3⟩ := writes_blind ws (fun v hv => hw v (List.mem_cons_of_mem _ hv)) h1
      refine ⟨a1, a2.trans h2, ?_⟩
      have hb := ((((Rtl.Chip.atRest_blind h).replicate 322).append (Rtl.Chip.write_blind h w.1 w.2)).append
        ((Rtl.Chip.atRest_blind h1).replicate 3)).append a3
      rw [h2] at hb
      have e : List.replicate (326 * (w :: ws).length) st.outputs = List.replicate 322 st.outputs ++ [st.outputs] ++
          List.replicate 3 st.outputs ++ List.replicate (326 * ws.length) st.outputs := by
        rw [show [st.outputs] = List.replicate 1 st.outputs from rfl, List.replicate_append_replicate, List.replicate_append_replicate,
          List.replicate_append_replicate, List.length_cons]
        congr 1; omega
      have e' : sessionOps (w :: ws) = List.replicate 322 none ++ [some (.write w.1 w.2)] ++ List.replicate 3 none ++ sessionOps ws := by
        simp only [sessionOps, List.flatMap_cons]; rfl
      rw [e, e']
      exact hb

/-- The writes of a load leave a chip at rest at rest, with the same outputs. -/
theorem loadAll_quiet (c : Fin 3 → Config) (mem : BitVec 5 → BitVec 16) (pc : Fin 3 → BitVec 5) : ∀ w ∈ loadAll c mem pc, ∀ st : ChipState,
    atRest st = true → atRest (st.hostWrite w.1 w.2) = true ∧ (st.hostWrite w.1 w.2).outputs = st.outputs := by
  intro w hw st h
  unfold loadAll at hw
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨a, -, rfl⟩ := List.mem_map.mp hw
    dsimp only
    rw [write_imem]; exact ⟨h, rfl⟩
  · obtain ⟨m, -, hw⟩ := List.mem_flatMap.mp hw
    obtain ⟨k1, k2, k3, k4, k5⟩ := write_config st m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> dsimp only
    · rw [k1]; exact ⟨h, rfl⟩
    · rw [k2]; exact ⟨h, rfl⟩
    · rw [k3]; exact ⟨h, rfl⟩
    · rw [k4]; exact ⟨h, rfl⟩
    · rw [k5]
      refine ⟨?_, rfl⟩
      obtain ⟨h1, h2, h3⟩ := Rtl.Chip.atRest_iff.mp h
      refine Rtl.Chip.atRest_iff.mpr ⟨by simp [ChipState.setSM, h1], h2, fun i hi => ?_⟩
      rw [sm_setSM (by rw [h1]; exact m.isLt)]
      split
      · exact h3 m m.isLt
      · exact h3 i hi

/-- The writes that put words into the TX FIFOs leave a chip at rest at rest, with the same
outputs. -/
theorem queue_quiet (q : Fin 3 → List (BitVec 32)) : ∀ w ∈ queue q, ∀ st : ChipState, atRest st = true →
    atRest (st.hostWrite w.1 w.2) = true ∧ (st.hostWrite w.1 w.2).outputs = st.outputs := by
  intro w hw st h
  obtain ⟨m, -, hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hw
  exact Rtl.Chip.push_rest h m v

/-! ## A session -/

/-- The clock of its SPI frame in which an access is served: a register is read after the address
and written after the last bit. -/
def Bus.slot : Bus → Nat
  | .pop _ => 66
  | _ => 322

/-- One thing that the host does: an access to the PIO, or nothing for `n` clocks. -/
inductive Act where
  | access (a : Bus)
  | rest (n : Nat)
  deriving DecidableEq, Repr

/-- What an act is on the SPI pins: a frame, or clocks of rest. -/
def Act.spi : Act → SpiAct
  | .access a => match a.op with
      | .write r v => .write r v
      | .read r => .read r
  | .rest n => .rest n

/-- What the PIO sees of an act, clock by clock. A frame has 326 clocks. -/
def Act.bus : Act → List (Option Bus)
  | .access a => List.replicate a.slot none ++ [some a] ++ List.replicate (325 - a.slot) none
  | .rest n => List.replicate n none

/-- A pause is the same whether it's written as accesses of the PIO block or as operations of the
chip. -/
theorem map_quiet (n : Nat) : (List.replicate n (none : Option Bus)).map (·.map Bus.op) = List.replicate n none := List.map_replicate

/-- The SPI frame of an act does for the chip what the PIO sees of it. -/
theorem Act.ops (x : Act) : x.spi.ops = x.bus.map (·.map Bus.op) := by
  cases x with
  | rest n => exact (map_quiet n).symm
  | access a =>
      show _ = List.map (fun o : Option Bus => o.map Bus.op) (List.replicate a.slot none ++ [some a] ++ List.replicate (325 - a.slot) none)
      rw [List.map_append, List.map_append, map_quiet, map_quiet]
      cases a <;> rfl

/-- An access that an act brings to the PIO is the act itself. -/
theorem Act.mem_bus {x : Act} {b : Bus} (h : some b ∈ x.bus) : x = .access b := by
  cases x with
  | rest n => exact absurd (List.eq_of_mem_replicate h) (by simp)
  | access a =>
      rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact absurd (List.eq_of_mem_replicate h) (by simp)
        · rw [List.mem_singleton, Option.some.injEq] at h; rw [h]
      · exact absurd (List.eq_of_mem_replicate h) (by simp)

/-- What the host reads in two lists of accesses, one after the other, is what it reads in the first
and then what it reads in the second. -/
theorem busReads_append : ∀ (p q : List (Option Bus)) (k : Nat) (st : ChipState) (env : Env), busReads (p ++ q) k st env =
    busReads p k st env ++ busReads q (k + p.length) (runL (p.map (·.map Bus.op)) k st env).2.1 (runL (p.map (·.map Bus.op)) k st env).2.2
  | [], _, _, _, _ => rfl
  | a :: p, q, k, st, env => by
      show chipReads st a ++ busReads (p ++ q) (k + 1) _ _ = (chipReads st a ++ busReads p (k + 1) _ _) ++ _
      rw [busReads_append p q, List.append_assoc, List.length_cons, show k + (p.length + 1) = k + 1 + p.length by omega]
      rfl

/-- A pause reads nothing. -/
theorem busReads_quiet : ∀ (n k : Nat) (st : ChipState) (env : Env), busReads (List.replicate n none) k st env = []
  | 0, _, _, _ => rfl
  | n + 1, k, _, _ => busReads_quiet n (k + 1) _ _

section
-- the terms below hold whole sessions, and the elaborator must not evaluate one
attribute [local irreducible] runL ChipState.hostRead

/-- The reads of a session over SPI are those that the PIO sees. -/
theorem readsM_eq : ∀ (acts : List Act) (k : Nat) (st : ChipState) (env : Env),
    readsM (acts.map Act.spi) k st env = busReads (acts.flatMap Act.bus) k st env
  | [], _, _, _ => rfl
  | x :: acts, k, st, env => by
      have ih := readsM_eq acts (k + x.spi.ops.length) (runL x.spi.ops k st env).2.1 (runL x.spi.ops k st env).2.2
      have hl : x.bus.length = x.spi.ops.length := by rw [Act.ops, List.length_map]
      rw [List.flatMap_cons, busReads_append, hl, ← Act.ops x, ← ih]
      cases x with
      | rest n => rw [show busReads (Act.rest n).bus k st env = [] from busReads_quiet n k st env]; rfl
      | access a =>
          have h : busReads (Act.access a).bus k st env = chipReads (runL (List.replicate a.slot none) k st env).2.1 (some a) := by
            show busReads (List.replicate a.slot none ++ [some a] ++ List.replicate (325 - a.slot) none) k st env = _
            rw [busReads_append, busReads_append, busReads_quiet, busReads_quiet, List.nil_append, List.append_nil, map_quiet]
            exact List.append_nil _
          rw [h]
          cases a <;> rfl

end

/-- The accesses of a session on every clock from the one in which the machines start: the rest of
the frame that switches them on, then `acts`. -/
def later (acts : List Act) : List (Option Bus) := List.replicate 3 none ++ acts.flatMap Act.bus

/-- A session with a block in the place of the chip, beside `env`. While the chip is loaded the pins
show `os`, and for 323 clocks more, until the machines are on, what the block `b` drives. Then the
block runs from `b`, and the host does `acts` (`board`). Before the session the pads were low for a
long time, as the registers of the chip have it after reset. -/
def onBoard (g : GpioCfg) (bypass : BitVec 32) (clock : Inlet → Option Bus → Block → Option Block) (os : List ChipOut) (b : Block) (acts : List Act)
    (env : Env) : Option Trace :=
  let os := os ++ List.replicate 323 (b.ports g)
  let x := arrive g bypass os 0 (.still (levelsAt g ⟨0, 0, 0⟩ 0)) env
  (board g bypass clock (later acts) os.length x.1 b x.2).map fun r => { r with pins := os ++ r.pins }

/-- The host sends the register writes `ws` and then does `acts`. -/
def host (ws : List (BitVec 7 × Corollary.Word)) (acts : List Act) : List SpiAct := ws.map (fun w => .write w.1 w.2) ++ acts.map Act.spi

/-- **What the Verilog does in a session.** From reset, the host does `xs` on the SPI pins, beside
`env`, which sees the output pins and drives the other inputs. Then the output pins show `r.pins` in
every clock, and in its read frames the host sees the words `r.words` on MISO, or any words where
`r.words` leaves them open. At the end the RX FIFOs, the IRQ flags and the environment are those of
`r`. -/
structure Plays (xs : List SpiAct) (env : Env) (r : Trace) : Prop where
  pins : (loopF (xs.flatMap SpiAct.wave) 0 resetF env).1 = r.pins
  words : ∃ got, seesF xs 0 resetF env = got.map onMiso ∧ Tells r.words got
  rx : ∀ m : Fin 3, rxOfR (loopF (xs.flatMap SpiAct.wave) 0 resetF env).2.1.chip m = (r.block.get m).s.rx
  irq : (loopF (xs.flatMap SpiAct.wave) 0 resetF env).2.1.chip.top.ch_irq_0 = r.block.irq
  env : (loopF (xs.flatMap SpiAct.wave) 0 resetF env).2.2 = r.env

/-- The writes `ws`, sent over SPI from reset, load the chip as the block `b` is loaded: the pins
show `os` meanwhile, whatever is at the pads, and at the end every machine is off, the chip holds
the same as `b`, with the dividers at the same place, and `g` is in its inversion registers. -/
def Loads (c : Fin 3 → Config) (mem : BitVec 5 → BitVec 16) (g : GpioCfg) (ws : List (BitVec 7 × Corollary.Word)) (os : List ChipOut) (b : Block) :
    Prop :=
  ∃ st : ChipState, Blind (sessionOps ws) {} os st ∧ atRest st = true ∧ st.gpio = g ∧ Agree c mem (fun _ => false) st b ∧
    ∀ m : Fin 3, (b.get m).count = (st.sm m).divCount + 1 ∧ (b.get m).frac = 0

section

variable {c : Fin 3 → Config} {mem : BitVec 5 → BitVec 16} {on : Fin 3 → Bool}

/-- Switching machines on keeps the agreement between the chip and the block, as long as their clock
dividers stand at the same place. -/
theorem Agree.enable {st : ChipState} {b : Block} (h : Agree c mem (fun _ => false) st b)
    (hd : ∀ m : Fin 3, (b.get m).count = (st.sm m).divCount + 1 ∧ (b.get m).frac = 0) (on : Fin 3 → Bool) :
    Agree c mem on (Corollary.Proofs.enable st (mask on)) b ∧ (Corollary.Proofs.enable st (mask on)).gpio = st.gpio := by
  have key : ∀ x y z : Bool, x.toNat + 2 * y.toNat + 4 * z.toNat < 16 ∧ (BitVec.ofNat 4 (x.toNat + 2 * y.toNat + 4 * z.toNat)).getLsbD 0 = x ∧
      (BitVec.ofNat 4 (x.toNat + 2 * y.toNat + 4 * z.toNat)).getLsbD 1 = y ∧
      (BitVec.ofNat 4 (x.toNat + 2 * y.toNat + 4 * z.toNat)).getLsbD 2 = z := by decide
  obtain ⟨k1, k2, k3, k4⟩ := key (on 0) (on 1) (on 2)
  have e : Corollary.Proofs.enable st (mask on) = { st with enabled := BitVec.ofNat 4 (mask on) } := Corollary.Lanes.enable_eq h.size ⟨_, k1⟩
  rw [e]
  refine ⟨⟨h.size, h.cfg, h.imem, fun m => ?_, fun m => ⟨(h.machine m).regs, (h.machine m).due, fun _ => hd m⟩, h.shared⟩, rfl⟩
  match m with
  | 0 => exact k2
  | 1 => exact k3
  | 2 => exact k4

section
-- the terms below hold whole sessions, and the elaborator must not evaluate one
attribute [local irreducible] runL loopF seesF readsM busReads

/-- **From one clock to the RTL pins.** The host loads the chip with the writes `ws`
(`Loads`), switches the machines `on` and does `acts`, all over SPI from reset. If the chip follows
a block that moves by `clock`, and that block gets through the session in the place of the chip
(`onBoard`) with the levels that the chip gets (`asChip`), then the Verilog does what the block
does. -/
theorem on_pins {clock : BitVec 32 → Option Bus → Block → Option Block} (hk : Follows c mem on clock) {g : GpioCfg} {bypass : BitVec 32}
    {ws : List (BitVec 7 × Corollary.Word)} {os : List ChipOut} {b0 : Block} (hl : Loads c mem g ws os b0) (acts : List Act) (env : Env) {r : Trace}
    (hb : onBoard g bypass (asChip clock) os b0 acts env = some r) : Plays (host (ws ++ [switchOn on]) acts) env r := by
  obtain ⟨st, hB0, hrest, rfl, hag, hdiv⟩ := hl
  obtain ⟨hon, hgpio⟩ := hag.enable hdiv on
  -- up to the clock in which the machines start
  have hboot := hB0.append (Rtl.Chip.enable_blind hrest (mask on))
  rw [hag.ports] at hboot
  unfold onBoard at hb
  dsimp only at hb
  generalize os ++ List.replicate 323 (b0.ports st.gpio) = os' at hb hboot
  obtain ⟨r1, hb1, rfl⟩ := Option.map_eq_some_iff.mp hb
  obtain ⟨hc, he⟩ := Carries.arrive (g := st.gpio) (bypass := bypass) os' 0 (0, 0, env) (.still (levelsAt st.gpio ⟨0, 0, 0⟩ 0))
    ⟨levelsAt_pads _ ⟨0, 0, 0⟩ 0, levelsAt_pads _ ⟨0, 0, 0⟩ 0⟩
  generalize hx : beside os' 0 (0, 0, env) = x at hc he
  dsimp only at he
  rw [he] at hb1
  have hB := hboot.2 0 (0, 0, env)
  dsimp only at hB
  rw [show withSync 0 0 ({} : ChipState) = {} from rfl, hx] at hB
  have hlen := hboot.1
  have hs : sessionOps (ws ++ [switchOn on]) =
      (sessionOps ws ++ (List.replicate 322 none ++ [some (.write Corollary.Reg.ctrl (BitVec.ofNat 32 (mask on)))])) ++ List.replicate 3 none := by
    unfold sessionOps
    rw [List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    rfl
  generalize sessionOps ws ++ (List.replicate 322 none ++ [some (.write Corollary.Reg.ctrl (BitVec.ofNat 32 (mask on)))]) = ops at hB hlen hs
  -- from there on
  have hag' : Agree c mem on (withSync x.1 x.2.1 (Corollary.Proofs.enable st (mask on))) b0 :=
    ⟨hon.size, hon.cfg, hon.imem, hon.enabled, hon.machine, hon.shared⟩
  obtain ⟨h1, h2, h3, h4⟩ := board_eq hk (later acts) os'.length hag'
    (show Carries (Corollary.Proofs.enable st (mask on)).gpio x.1 x.2.1 _ by rw [hgpio]; exact hc)
    (show board (Corollary.Proofs.enable st (mask on)).gpio bypass (asChip clock) _ _ _ b0 x.2.2 = _ by rw [hgpio]; exact hb1)
  generalize withSync x.1 x.2.1 (Corollary.Proofs.enable st (mask on)) = S at hB h1 h2 h3 h4
  -- the session on the SPI pins
  have hw : ∀ ws : List (BitVec 7 × Corollary.Word), (ws.map fun w => SpiAct.write w.1 w.2).flatMap SpiAct.ops = sessionOps ws := by
    intro ws
    induction ws with
    | nil => rfl
    | cons w ws ih => rw [List.map_cons, List.flatMap_cons, ih]; rfl
  have ha : ∀ acts : List Act, (acts.map Act.spi).flatMap SpiAct.ops = (acts.flatMap Act.bus).map (·.map Bus.op) := by
    intro acts
    induction acts with
    | nil => rfl
    | cons x acts ih => rw [List.map_cons, List.flatMap_cons, ih, List.flatMap_cons, List.map_append, Act.ops]
  have hops : (host (ws ++ [switchOn on]) acts).flatMap SpiAct.ops = ops ++ (later acts).map (·.map Bus.op) := by
    unfold host later
    rw [List.flatMap_append, hw, ha, hs, List.map_append, List.append_assoc, map_quiet]
  have hreads : ∀ a, SpiAct.read a ∈ host (ws ++ [switchOn on]) acts → a ≠ Corollary.Reg.gpioIn := by
    intro a h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨w, -, h⟩ := List.mem_map.mp h; exact absurd h (by simp)
    · obtain ⟨x, -, h⟩ := List.mem_map.mp h
      cases x with
      | rest n => exact absurd h (by simp [Act.spi])
      | access b =>
          cases b with
          | pop m =>
              obtain rfl := SpiAct.read.inj h
              exact (by decide : ∀ m : Fin 3, Corollary.Reg.rxf m ≠ Corollary.Reg.gpioIn) m
          | _ => exact absurd h (by simp [Act.spi, Bus.op])
  obtain ⟨e1, e2, e3, e4⟩ := Rtl.Chip.acts_eq (host (ws ++ [switchOn on]) acts) 0 resetF {} env Rtl.Chip.between_reset hreads
  rw [hops, Rtl.Chip.runL_append, ← hlen, Nat.zero_add, hB] at e1 e2 e3
  have hr : readsM (host (ws ++ [switchOn on]) acts) 0 {} env = busReads (later acts) os'.length S x.2.2 := by
    unfold host later
    rw [Rtl.Chip.readsM_writes, readsM_eq, hs, busReads_append, busReads_quiet, List.nil_append, map_quiet, Rtl.Chip.runL_append, ← hlen, hB,
      List.length_append, ← hlen, Nat.zero_add, Nat.zero_add]
    rfl
  refine ⟨?_, ⟨_, e4, ?_⟩, fun m => ?_, ?_, ?_⟩
  · rw [e1]; exact congrArg (os' ++ ·) h1
  · rw [hr]; exact h4
  · unfold rxOfR
    rw [Rtl.Chip.sm_eq e2.holds]
    exact (h2.machine m).regs.fields.2.2.2.2
  · exact (Rtl.Chip.irq_holds e2.holds).trans (congrArg Corollary.Shared.irq h2.shared)
  · exact e3.trans h3

end

/-- What a block does on the board while it is `steady`, it does with either way in. -/
theorem onBoard_steady {clock : BitVec 32 → Option Bus → Block → Option Block} (hk : Looks c mem on clock) {g : GpioCfg} {bypass : BitVec 32}
    {os : List ChipOut} {b0 : Block} {acts : List Act} {env : Env} {r : Trace} (hb : onBoard g bypass (steady c mem on clock) os b0 acts env = some r) :
    onBoard g bypass (asRp2040 clock) os b0 acts env = some r ∧ onBoard g bypass (asChip clock) os b0 acts env = some r := by
  obtain ⟨r1, h1, rfl⟩ := Option.map_eq_some_iff.mp hb
  obtain ⟨h2, h3⟩ := board_steady hk _ _ h1
  exact ⟨Option.map_eq_some_iff.mpr ⟨r1, h2, rfl⟩, Option.map_eq_some_iff.mpr ⟨r1, h3, rfl⟩⟩

/-- **A block of the RP2040 with its own way in.** `on_pins` for a block that gets through the
session `steady`: on every clock, each GPIO at which one of its machines looks has the level that it
would have for the chip. Then the Verilog does what the RP2040 does. -/
theorem steady_on_pins {clock : BitVec 32 → Option Bus → Block → Option Block} (hk : Follows c mem on clock) (hs : Looks c mem on clock) {g : GpioCfg}
    {bypass : BitVec 32} {ws : List (BitVec 7 × Corollary.Word)} {os : List ChipOut} {b0 : Block} (hl : Loads c mem g ws os b0) (acts : List Act) (env : Env)
    {r : Trace} (hb : onBoard g bypass (steady c mem on clock) os b0 acts env = some r) :
    onBoard g bypass (asRp2040 clock) os b0 acts env = some r ∧ Plays (host (ws ++ [switchOn on]) acts) env r :=
  ⟨(onBoard_steady hs hb).1, on_pins hk hl acts env (onBoard_steady hs hb).2⟩

/-- **A block of the RP2040 that looks only at inputs.** The stimulus `s` is what the pads of GPIO 0
to 7 and 15 to 19 get. An RP2040 whose stimulus is the same one clock earlier gets through the
session and looks at no GPIO outside `inputs D` (`within`), and the pins of `D` are never driven.
Then the Verilog, with `s` itself, does what this RP2040 does. -/
theorem inputs_on_pins_of {clock : BitVec 32 → Option Bus → Block → Option Block} (hk : Follows c mem on clock) (hs : Looks c mem on clock) {g : GpioCfg}
    {bypass : BitVec 32} {ws : List (BitVec 7 × Corollary.Word)} {os : List ChipOut} {b0 : Block} (hl : Loads c mem g ws os b0) (acts : List Act)
    (s : List (Nat × BitVec 20)) {D : BitVec 8} (h0 : bypass &&& inputs D = 0) {r : Trace}
    (hb : onBoard g bypass (within c mem on (inputs D) clock) os b0 acts (Rtl.Chip.later 1 (.stimulus s)) = some r) (hd : ∀ o ∈ r.pins, o.uioOe &&& D = 0) :
    onBoard g bypass (asRp2040 clock) os b0 acts (Rtl.Chip.later 1 (.stimulus s)) = some r ∧
      Plays (host (ws ++ [switchOn on]) acts) (.stimulus s) { r with env := .stimulus s } := by
  obtain ⟨r1, h1, rfl⟩ := Option.map_eq_some_iff.mp hb
  have ha := ahead_arrive (g := g) (s := s) h0 (os := os ++ List.replicate 323 (b0.ports g)) (by rw [List.length_append, List.length_replicate]; omega)
    (fun o ho => hd o (List.mem_append_left _ ho)) (.still (levelsAt g ⟨0, 0, 0⟩ 0)) (.still (levelsAt g ⟨0, 0, 0⟩ 0))
  have e : Rtl.Chip.later 1 (.stimulus s) = .stimulus (s.map fun x => (x.1 - 1, x.2)) := rfl
  have h1' := h1
  rw [show (arrive g bypass (os ++ List.replicate 323 (b0.ports g)) 0 (.still (levelsAt g ⟨0, 0, 0⟩ 0)) (Rtl.Chip.later 1 (.stimulus s))).2 =
    Rtl.Chip.later 1 (.stimulus s) by rw [e, arrive_stimulus]] at h1'
  obtain ⟨h2, h3⟩ := board_inputs hs h0 _ _ ha h1' fun o ho => hd o (List.mem_append_right _ ho)
  refine ⟨Option.map_eq_some_iff.mpr ⟨r1, ?_, rfl⟩, on_pins (bypass := bypass) hk hl acts _ (Option.map_eq_some_iff.mpr ⟨{ r1 with env := .stimulus s }, ?_, rfl⟩)⟩
  · rw [show (arrive g bypass (os ++ List.replicate 323 (b0.ports g)) 0 (.still (levelsAt g ⟨0, 0, 0⟩ 0)) (Rtl.Chip.later 1 (.stimulus s))).2 =
      Rtl.Chip.later 1 (.stimulus s) by rw [e, arrive_stimulus]]
    exact h2
  · rw [arrive_stimulus]; exact h3

/-- A session that forces no instruction doesn't force one in any clock either. -/
theorem no_force {acts : List Act} (nf : ∀ m w, .access (.force m w) ∉ acts) (m : Fin 3) (w : BitVec 16) : some (.force m w) ∉ later acts := by
  intro h
  rcases List.mem_append.mp h with h | h
  · exact absurd (List.eq_of_mem_replicate h) (by simp)
  · obtain ⟨x, h1, h2⟩ := List.mem_flatMap.mp h
    exact nf m w (Act.mem_bus h2 ▸ h1)

/-- **A program that is `Manual`, on the board.** The datasheet says what happens on every clock of
the session, for any host that forces no instruction and whatever levels `v` the machines see, and a
block that moves in another `way` gets through too, if that is the same as long as nothing waits in
the instruction latches. -/
theorem Manual.onBoard (hc : Manual c mem on) (g : GpioCfg) (bypass : BitVec 32) {v : Inlet → Block → BitVec 32} {way : Inlet → Option Bus → Block → Option Block}
    (hw : ∀ i a b, (∀ m, (b.get m).s.Fetches) → way i a b = Block.clock c mem on (v i b) a b) (os : List ChipOut) {b0 : Block}
    (hf : ∀ m, (b0.get m).s.Fetches) {acts : List Act} (nf : ∀ m w, .access (.force m w) ∉ acts) (env : Env) :
    ∃ r, Pio.onBoard g bypass way os b0 acts env = some r ∧ Pio.onBoard g bypass (fun i a b => Block.clock c mem on (v i b) a b) os b0 acts env = some r := by
  obtain ⟨r, h1, h2⟩ := board_manual hc g bypass hw (later acts) (os ++ List.replicate 323 (b0.ports g)).length
    (arrive g bypass (os ++ List.replicate 323 (b0.ports g)) 0 (.still (levelsAt g ⟨0, 0, 0⟩ 0)) env).1
    (arrive g bypass (os ++ List.replicate 323 (b0.ports g)) 0 (.still (levelsAt g ⟨0, 0, 0⟩ 0)) env).2 hf (no_force nf)
  exact ⟨{ r with pins := (os ++ List.replicate 323 (b0.ports g)) ++ r.pins }, Option.map_eq_some_iff.mpr ⟨r, h1, rfl⟩,
    Option.map_eq_some_iff.mpr ⟨r, h2, rfl⟩⟩

section

variable {g : GpioCfg} {ws : List (BitVec 7 × Corollary.Word)} {os : List ChipOut} {b0 : Block} {acts : List Act}

/-- **A program without autopush and autopull, with the inputs of the chip.** The session of
`on_pins` for a program that is `Manual` and a host that forces no instruction, with no condition on
the run: the Verilog does what a block of the RP2040 does that gets the levels of the pins as the
chip does. -/
theorem Manual.chip_on_pins (hc : Manual c mem on) (bypass : BitVec 32) (hl : Loads c mem g ws os b0) (hf : ∀ m, (b0.get m).s.Fetches)
    (nf : ∀ m w, .access (.force m w) ∉ acts) (env : Env) :
    ∃ r, Pio.onBoard g bypass (asChip (Block.clock c mem on)) os b0 acts env = some r ∧ Plays (host (ws ++ [switchOn on]) acts) env r := by
  obtain ⟨r, h1, h2⟩ := hc.onBoard g bypass (v := fun i b => b.sees i) (way := asChip (Pio.calmClock c mem on)) (fun i a b h => hc.calmClock h _ a) os hf nf env
  exact ⟨r, h2, on_pins (follows_calm hc.fits) hl acts env h1⟩

/-- **A program without autopush and autopull, on the RTL pins.** The same session with
an RP2040 that has its own way in. The datasheet says what it does on every clock, and the Verilog
does the same if the run is `steady`. -/
theorem Manual.on_pins (hc : Manual c mem on) (bypass : BitVec 32) (hl : Loads c mem g ws os b0) (hf : ∀ m, (b0.get m).s.Fetches)
    (nf : ∀ m w, .access (.force m w) ∉ acts) (env : Env) :
    ∃ r, Pio.onBoard g bypass (asRp2040 (Block.clock c mem on)) os b0 acts env = some r ∧
      ((Pio.onBoard g bypass (steady c mem on (Block.clock c mem on)) os b0 acts env).isSome = true → Plays (host (ws ++ [switchOn on]) acts) env r) := by
  obtain ⟨r, -, h1⟩ := hc.onBoard g bypass (v := fun i _ => i.seen) (way := asRp2040 (Block.clock c mem on)) (fun _ _ _ _ => rfl) os hf nf env
  refine ⟨r, h1, fun hs => ?_⟩
  obtain ⟨r', hr⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨h2, h3⟩ := onBoard_steady clock_gpios hr
  obtain ⟨r2, h4, h5⟩ := hc.chip_on_pins bypass hl hf nf env
  obtain rfl : r' = r := Option.some.inj (h2.symm.trans h1)
  obtain rfl : r' = r2 := Option.some.inj (h3.symm.trans h4)
  exact h5

/-- A program that is `Manual` and looks at no GPIO gets through every session `steady`. -/
theorem Manual.blind_steady (hc : Manual c mem on) (hm : ∀ m a, gpiosOf (c m) (mem a) = 0) (g : GpioCfg) (bypass : BitVec 32) (os : List ChipOut)
    (hf : ∀ m, (b0.get m).s.Fetches) (nf : ∀ m w, .access (.force m w) ∉ acts) (env : Env) :
    (Pio.onBoard g bypass (steady c mem on (Block.clock c mem on)) os b0 acts env).isSome = true := by
  obtain ⟨r, h1, -⟩ := hc.onBoard g bypass (v := fun i _ => i.seen) (way := steady c mem on (Block.clock c mem on)) (fun i a b h => by
    have := gpios_fetched (c := c) (mem := mem) (on := on) (fun m => (h m).1) (M := 0) (fun m a => by rw [hm m a]; exact BitVec.zero_and)
    rw [show ~~~(0 : BitVec 32) = BitVec.allOnes 32 from rfl, BitVec.and_allOnes] at this
    unfold steady
    rw [this]; exact ite_eq_left BitVec.zero_and) os hf nf env
  rw [h1]; rfl

/-- **A program that looks only at inputs.** It is `Manual`, and its words look at no GPIO outside
`inputs D`: they look at GPIO 15 to 19, and in GPIO 0 to 7 only at the pins of `D`. These are inputs
when the machines start and while the chip is loaded, and no word sets their directions. `r` is what
the datasheet says for an RP2040 whose stimulus is `s` one clock earlier and in which none of the
pins `inputs D` bypasses its synchronizer (`h0`). The Verilog with the stimulus `s` does the same,
with no condition on the run. -/
theorem Manual.inputs_on_pins (hc : Manual c mem on) {bypass : BitVec 32} {D : BitVec 8} (hm : ∀ m a, gpiosOf (c m) (mem a) &&& ~~~inputs D = 0)
    (ht : ∀ m a, turnedBy (c m) (mem a) &&& D.setWidth 32 = 0) (h0 : bypass &&& inputs D = 0) (hl : Loads c mem g ws os b0) (hf : ∀ m, (b0.get m).s.Fetches)
    (nf : ∀ m w, .access (.force m w) ∉ acts) (ho : ∀ o ∈ os, o.uioOe &&& D = 0) (hb : (b0.ports g).uioOe &&& D = 0) (s : List (Nat × BitVec 20)) :
    ∃ r, Pio.onBoard g bypass (asRp2040 (Block.clock c mem on)) os b0 acts (Rtl.Chip.later 1 (.stimulus s)) = some r ∧
      Plays (host (ws ++ [switchOn on]) acts) (.stimulus s) { r with env := .stimulus s } := by
  obtain ⟨r, h1, h2⟩ := hc.onBoard g bypass (v := fun i _ => i.seen) (way := within c mem on (inputs D) (Pio.calmClock c mem on)) (fun i a b h => by
    unfold within
    rw [ite_eq_left (gpios_fetched (fun m => (h m).1) hm)]
    exact hc.calmClock h _ a) os hf nf (Rtl.Chip.later 1 (.stimulus s))
  have hd : ∀ o ∈ r.pins, o.uioOe &&& D = 0 := by
    obtain ⟨r1, h3, rfl⟩ := Option.map_eq_some_iff.mp h2
    intro o h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · exact ho o h
      · rw [List.eq_of_mem_replicate h]; exact hb
    · exact board_turns hc ht _ _ hf (no_force nf) hb h3 o h
  exact ⟨r, h2, (inputs_on_pins_of (follows_calm hc.fits) calm_gpios hl acts s h0 h1 hd).2⟩

end

/-! ## From reset, for all programs -/

/-- The pins while a program is loaded: low, with GPIO 0 to 7 as inputs, for 326 clocks for each of
the 47 register writes and for each word in `q`.
-/
def loading (q : Fin 3 → List (BitVec 32)) : List ChipOut :=
  List.replicate (326 * (47 + ((q 0).length + ((q 1).length + (q 2).length)))) ⟨0, 0, 0⟩

/-- **Any program can be loaded.** From reset, the writes of `loadAll` and `queue` over SPI bring
the chip to where `Block.start` has a block of the RP2040: the program memory `mem`, the
configurations `c`, the start addresses `pc` and up to four words for every TX FIFO. Until then the
pins show `loading`, whatever is at the pads. -/
theorem loads_start (c : Fin 3 → Config) (mem : BitVec 5 → BitVec 16) (pc : Fin 3 → BitVec 5) {q : Fin 3 → List (BitVec 32)}
    (hq : ∀ m, (q m).length ≤ 4) : Loads c mem {} (loadAll c mem pc ++ queue q) (loading q) (.start pc q) := by
  obtain ⟨b1, -, b3⟩ := writes_blind (loadAll c mem pc ++ queue q)
    (fun w hw => (List.mem_append.mp hw).elim (loadAll_quiet c mem pc w) (queue_quiet q w)) (show atRest ({} : ChipState) = true by decide)
  have hlen : (loadAll c mem pc ++ queue q).length = 47 + ((q 0).length + ((q 1).length + (q 2).length)) := by
    have h1 : (loadAll c mem pc).length = 47 := rfl
    have h2 : (queue q).length = (q 0).length + ((q 1).length + (q 2).length) := by
      unfold queue
      rw [flatMap_three]
      simp only [txW, List.length_append, List.length_map, List.length_nil, Nat.add_zero]
    rw [List.length_append, h1, h2]
  have hst : writes (loadAll c mem pc ++ queue q) {} = start c mem (fun _ => false) pc q := by
    rw [writes_append, writes_loadAll, writes_queue c mem _ pc hq]
  rw [hst] at b1 b3
  rw [hlen, show ({} : ChipState).outputs = ⟨0, 0, 0⟩ by decide] at b3
  refine ⟨_, b3, b1, rfl, agree_start c mem _ pc q, fun m => ?_⟩
  match m with
  | 0 | 1 | 2 => exact ⟨rfl, rfl⟩

section

variable (pc : Fin 3 → BitVec 5) {q : Fin 3 → List (BitVec 32)} (hq : ∀ m, (q m).length ≤ 4) {acts : List Act} (nf : ∀ m w, .access (.force m w) ∉ acts)
include hq

/-- **All programs, with the inputs of the chip.** `mem` is the program memory, `c` the three
configurations, `pc` the start addresses and `q` up to four words for each TX FIFO. From reset, the
host sends the writes that load them and switch the machines `on` over SPI, and then does `acts`:
writes to the FIFOs, IRQ flags and instruction registers, reads of the RX FIFOs and rests, in any
order and number. A block of the RP2040 is in the place of the chip, beside the same environment,
and its machines get the levels of the pins as those of the chip do (`asChip`). When its run passes
the check `calmClock` on every clock, the Verilog does what the block does: the same pins in every
clock, the same words for the host (`Plays`). -/
theorem calm_chip_on_pins (hc : ∀ m, (c m).Fits) (bypass : BitVec 32) (env : Env) {r : Trace}
    (hb : onBoard {} bypass (asChip (calmClock c mem on)) (loading q) (.start pc q) acts env = some r) :
    Plays (host (loadAll c mem pc ++ queue q ++ [switchOn on]) acts) env r :=
  on_pins (follows_calm hc) (loads_start c mem pc hq) acts env hb

/-- **What autopull does on the chip.** `calm_chip_on_pins` for a block whose autopull doesn't wait
for the end of a cycle (`promptClock`). By the datasheet an `OUT` that finds the OSR exhausted with
a word waiting stalls for one cycle, and on the chip it doesn't. With this block there is no
condition on the use of the OSR. -/
theorem prompt_chip_on_pins (hc : ∀ m, (c m).Fits) (bypass : BitVec 32) (env : Env) {r : Trace}
    (hb : onBoard {} bypass (asChip (promptClock c mem on)) (loading q) (.start pc q) acts env = some r) :
    Plays (host (loadAll c mem pc ++ queue q ++ [switchOn on]) acts) env r :=
  on_pins (follows_prompt hc) (loads_start c mem pc hq) acts env hb

/-- **All programs, on the RTL pins.** `calm_chip_on_pins` for a block of the RP2040 with
its own way in, whose run is also `steady`: `r` is what the RP2040 does, and the Verilog does the
same. -/
theorem calm_on_pins (hc : ∀ m, (c m).Fits) (bypass : BitVec 32) (env : Env) {r : Trace}
    (hb : onBoard {} bypass (steady c mem on (calmClock c mem on)) (loading q) (.start pc q) acts env = some r) :
    onBoard {} bypass (asRp2040 (calmClock c mem on)) (loading q) (.start pc q) acts env = some r ∧
      Plays (host (loadAll c mem pc ++ queue q ++ [switchOn on]) acts) env r :=
  steady_on_pins (follows_calm hc) calm_gpios (loads_start c mem pc hq) acts env hb

/-- `calm_on_pins` for a block whose autopull doesn't wait for the end of a cycle
(`promptClock`). -/
theorem prompt_on_pins (hc : ∀ m, (c m).Fits) (bypass : BitVec 32) (env : Env) {r : Trace}
    (hb : onBoard {} bypass (steady c mem on (promptClock c mem on)) (loading q) (.start pc q) acts env = some r) :
    onBoard {} bypass (asRp2040 (promptClock c mem on)) (loading q) (.start pc q) acts env = some r ∧
      Plays (host (loadAll c mem pc ++ queue q ++ [switchOn on]) acts) env r :=
  steady_on_pins (follows_prompt hc) prompt_gpios (loads_start c mem pc hq) acts env hb

include nf

/-- **Every program without autopush and autopull, with the inputs of the chip.** The session of
`calm_chip_on_pins` for a program that is `Manual` and a host that forces no instruction. There is
no condition on the run: the datasheet says what a block of the RP2040 in the place of the chip does
on every clock when its machines get the levels of the pins as those of the chip do, beside every
environment `env`, and the Verilog does the same. -/
theorem chip_on_pins (hc : Manual c mem on) (bypass : BitVec 32) (env : Env) :
    ∃ r, onBoard {} bypass (asChip (Block.clock c mem on)) (loading q) (.start pc q) acts env = some r ∧
      Plays (host (loadAll c mem pc ++ queue q ++ [switchOn on]) acts) env r :=
  hc.chip_on_pins bypass (loads_start c mem pc hq) (fetches_start pc q) nf env

/-- **Every program without autopush and autopull, on the RTL pins.** The same session
with a block of the RP2040 that has its own way in, for any setting `bypass` of INPUT_SYNC_BYPASS.
The datasheet says what it does on every clock, and this is `r`. If the run is `steady`, that is, no
machine ever looks at a GPIO that has another level for the RP2040 than for the chip in this clock,
then the Verilog does the same. `differs_readback` is a program that is not, and there the two
differ. -/
theorem every_on_pins (hc : Manual c mem on) (bypass : BitVec 32) (env : Env) :
    ∃ r, onBoard {} bypass (asRp2040 (Block.clock c mem on)) (loading q) (.start pc q) acts env = some r ∧
      ((onBoard {} bypass (steady c mem on (Block.clock c mem on)) (loading q) (.start pc q) acts env).isSome = true →
        Plays (host (loadAll c mem pc ++ queue q ++ [switchOn on]) acts) env r) :=
  hc.on_pins bypass (loads_start c mem pc hq) (fetches_start pc q) nf env

/-- **A program that looks at no pin** does on the Verilog what it does on the RP2040, with no
condition on the run. -/
theorem blind_on_pins (hc : Manual c mem on) (hm : ∀ m a, gpiosOf (c m) (mem a) = 0) (bypass : BitVec 32) (env : Env) :
    ∃ r, onBoard {} bypass (asRp2040 (Block.clock c mem on)) (loading q) (.start pc q) acts env = some r ∧
      Plays (host (loadAll c mem pc ++ queue q ++ [switchOn on]) acts) env r := by
  obtain ⟨r, h1, h2⟩ := every_on_pins pc hq nf hc bypass env
  exact ⟨r, h1, h2 (hc.blind_steady hm {} bypass (loading q) (fetches_start pc q) nf env)⟩

/-- **A program that looks only at inputs** does on the Verilog what it does on an RP2040 whose
inputs change one clock earlier and don't bypass their synchronizers, with no condition on the run.
Its words look only at GPIO 15 to 19 and at the pins `D` of GPIO 0 to 7, set no direction of a pin
of `D`, and are `Manual`. `s` is any stimulus for the pads, and `h0` says that INPUT_SYNC_BYPASS is
0 for each of these pins. -/
theorem inputs_on_pins (hc : Manual c mem on) {bypass : BitVec 32} {D : BitVec 8} (hm : ∀ m a, gpiosOf (c m) (mem a) &&& ~~~inputs D = 0)
    (ht : ∀ m a, turnedBy (c m) (mem a) &&& D.setWidth 32 = 0) (h0 : bypass &&& inputs D = 0) (s : List (Nat × BitVec 20)) :
    ∃ r, onBoard {} bypass (asRp2040 (Block.clock c mem on)) (loading q) (.start pc q) acts (Rtl.Chip.later 1 (.stimulus s)) = some r ∧
      Plays (host (loadAll c mem pc ++ queue q ++ [switchOn on]) acts) (.stimulus s) { r with env := .stimulus s } :=
  hc.inputs_on_pins hm ht h0 (loads_start c mem pc hq) (fetches_start pc q) nf
    (fun o ho => by rw [List.eq_of_mem_replicate ho]; exact BitVec.zero_and)
    (by rw [show ((Block.start pc q).ports {}).uioOe = 0#8 from (by decide : (0#32).extractLsb' 0 8 ^^^ 0#8 = 0#8)]; exact BitVec.zero_and) s

end

/-! ## Loads with forced instructions -/

/-- A load whose effect was computed (`Rtl.Chip.Boots`), as those of the shipped images, which force
instructions to set levels and directions and may invert pins. -/
theorem loads_of_boots {ws : List (BitVec 7 × Corollary.Word)} {st : ChipState} (h : Rtl.Chip.Boots ws st)
    (hc : ∀ m : Fin 3, st.cfg m = (c m).chip) : Loads c st.imemFn st.gpio ws (Corollary.Lanes.expand (Rtl.Chip.bootRuns ws)) (.ofChip st) := by
  obtain ⟨h1, h2, -⟩ := Rtl.Chip.atRest_iff.mp h.rest
  have ha := agree_ofChip (c := c) h1 hc
  refine ⟨withSync 0 0 st, Rtl.Chip.chipBoot_blind h.eq, h.rest, rfl, ⟨ha.size, ha.cfg, ha.imem, fun m => ?_, fun m => ?_, ha.shared⟩, fun m => ?_⟩
  · show st.enabled.getLsbD m = false
    rw [h2]; exact BitVec.getLsbD_zero
  · exact ⟨(ha.machine m).regs, (ha.machine m).due, fun h => absurd h Bool.false_ne_true⟩
  · match m with
    | 0 | 1 | 2 => exact ⟨rfl, rfl⟩

end

end Pio
