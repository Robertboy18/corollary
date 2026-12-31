import Pio.Verilog
import Corollary.Lanes.Chip

/-!
# Evaluating sessions in the kernel

`onBoard` (`Pio/Verilog.lean`) says what a host sees when a PIO block of the RP2040 sits in the place
of our chip. To use that in an example, Lean's kernel has to work it out for a whole session, and
this file makes that possible.

`told` is the part of the answer that an example needs, what the host reads. It leaves out the list
of all outputs, and it's for a load after which the pads were quiet (`onBoard_told`). As in
`Corollary/Lanes/Chip.lean`, a block is evaluated before the next clock gets it (`Block.norm`), so
that a run doesn't pile up terms.
-/

namespace Pio

open Corollary (ChipOut GpioCfg Env)
open Corollary.Lanes (force force_eq forceVec forceVec_eq forceBool forceBool_eq forceInstr forceInstr_eq)

/-- `k l`, with the list of words `l` evaluated first. -/
def forceWords {β : Type _} : List (BitVec 32) → (List (BitVec 32) → β) → β
  | [], k => k []
  | w :: l, k => forceVec w fun w => forceWords l fun l => k (w :: l)

/-- The value is that of `k l`. -/
theorem forceWords_eq {β : Type _} : ∀ (l : List (BitVec 32)) (k : List (BitVec 32) → β), forceWords l k = k l
  | [], _ => rfl
  | w :: l, k => by rw [forceWords, forceVec_eq, forceWords_eq l]

/-- `k s`, with every field of `s` evaluated first. -/
def State.norm {β : Type _} (s : State) (k : State → β) : β :=
  match s with
  | ⟨pc, x, y, isr, isrCount, osr, osrCount, tx, rx, delay, latch, f1, f2, f3, f4, f5⟩ =>
      forceVec pc fun pc => forceVec x fun x => forceVec y fun y => forceVec isr fun isr => force isrCount fun isrCount =>
      forceVec osr fun osr => force osrCount fun osrCount => forceWords tx fun tx => forceWords rx fun rx => force delay fun delay =>
      forceInstr latch fun latch => forceBool f1 fun f1 => forceBool f2 fun f2 => forceBool f3 fun f3 => forceBool f4 fun f4 =>
      forceBool f5 fun f5 => k ⟨pc, x, y, isr, isrCount, osr, osrCount, tx, rx, delay, latch, f1, f2, f3, f4, f5⟩

/-- The value is that of `k s`. -/
theorem State.norm_eq {β : Type _} (s : State) (k : State → β) : s.norm k = k s := by
  cases s
  simp only [State.norm, force_eq, forceVec_eq, forceBool_eq, forceInstr_eq, forceWords_eq]

/-- `k b`, with every field of `b` evaluated first. -/
def Block.norm {β : Type _} (b : Block) (k : Block → β) : β :=
  match b with
  | ⟨⟨s0, c0, f0⟩, ⟨s1, c1, f1⟩, ⟨s2, c2, f2⟩, out, dir, irq⟩ =>
      s0.norm fun s0 => force c0 fun c0 => force f0 fun f0 => s1.norm fun s1 => force c1 fun c1 => force f1 fun f1 =>
      s2.norm fun s2 => force c2 fun c2 => force f2 fun f2 => forceVec out fun out => forceVec dir fun dir => forceVec irq fun irq =>
      k ⟨⟨s0, c0, f0⟩, ⟨s1, c1, f1⟩, ⟨s2, c2, f2⟩, out, dir, irq⟩

/-- The value is that of `k b`. -/
theorem Block.norm_eq {β : Type _} (b : Block) (k : Block → β) : b.norm k = k b := by
  obtain ⟨⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, _, _, _⟩ := b
  simp only [Block.norm, State.norm_eq, force_eq, forceVec_eq]

/-- `k i`, with every register of `i` evaluated first. -/
def Inlet.norm {β : Type _} (i : Inlet) (k : Inlet → β) : β :=
  match i with
  | ⟨s1, s2, v⟩ => forceVec s1 fun s1 => forceVec s2 fun s2 => forceVec v fun v => k ⟨s1, s2, v⟩

/-- The value is that of `k i`. -/
theorem Inlet.norm_eq {β : Type _} (i : Inlet) (k : Inlet → β) : i.norm k = k i := by
  cases i
  simp only [Inlet.norm, forceVec_eq]

/-- The words that the host reads in a session with the block `b`, after the words `acc`. It's
`none` when `board` is. -/
def told (g : GpioCfg) (bypass : BitVec 32) (clock : Inlet → Option Bus → Block → Option Block) :
    List (Option Bus) → Nat → Inlet → Block → Env → List (Option (BitVec 32)) → Option (List (Option (BitVec 32)))
  | [], _, _, _, _, acc => some acc
  | a :: bus, k, i, b, env, acc =>
      match clock i a b with
      | none => none
      | some b' => b'.norm fun b' => (i.clock bypass (levelsAt g (b.ports g) (env.pads k (b.ports g)).1)).norm fun i =>
          match a with
          | some (.pop m) => told g bypass clock bus (k + 1) i b' (env.pads k (b.ports g)).2 (acc ++ [(b.get m).s.rx.head?])
          | _ => told g bypass clock bus (k + 1) i b' (env.pads k (b.ports g)).2 acc

/-- `told` gives the words of `board`. -/
theorem board_told (g : GpioCfg) (bypass : BitVec 32) (clock : Inlet → Option Bus → Block → Option Block) : ∀ (bus : List (Option Bus)) (k : Nat)
    (i : Inlet) (b : Block) (env : Env) (acc : List (Option (BitVec 32))),
    told g bypass clock bus k i b env acc = (board g bypass clock bus k i b env).map fun r => acc ++ r.words
  | [], _, _, _, _, acc => by simp [told, board]
  | a :: bus, k, i, b, env, acc => by
      unfold told board
      cases clock i a b with
      | none => rfl
      | some b' =>
          dsimp only
          rw [Block.norm_eq, Inlet.norm_eq, Option.bind_some, Option.map_map]
          have ih := fun acc => board_told g bypass clock bus (k + 1) (i.clock bypass (levelsAt g (b.ports g) (env.pads k (b.ports g)).1)) b'
            (env.pads k (b.ports g)).2 acc
          have other : b.reads a = [] → told g bypass clock bus (k + 1) (i.clock bypass (levelsAt g (b.ports g) (env.pads k (b.ports g)).1)) b'
              (env.pads k (b.ports g)).2 acc = (board g bypass clock bus (k + 1) (i.clock bypass (levelsAt g (b.ports g) (env.pads k (b.ports g)).1)) b'
              (env.pads k (b.ports g)).2).map ((fun r : Trace => acc ++ r.words) ∘ fun r : Trace => (⟨b.ports g :: r.pins, b.reads a ++ r.words, r.block, r.env⟩ : Trace)) := by
            intro h
            rw [ih, h]; rfl
          cases a with
          | none => exact other rfl
          | some x => cases x with
            | pop m =>
                dsimp only
                rw [ih]
                congr 1
                funext r
                exact List.append_assoc _ _ _
            | _ => exact other rfl

/-- Beside pads that do not change, the registers of the way in are full of their levels after three
clocks. -/
theorem arrive_still {g : GpioCfg} {bypass : BitVec 32} {env : Env} {o : ChipOut} {p : BitVec 20} : ∀ (n k : Nat) (i : Inlet),
    (∀ j, j < n + 3 → env.pads (k + j) o = (p, env)) → arrive g bypass (List.replicate (n + 3) o) k i env = (.still (levelsAt g o p), env)
  | 0, k, i, h => by
      have h0 := h 0 (by omega)
      have h1 := h 1 (by omega)
      have h2 := h 2 (by omega)
      rw [Nat.add_zero] at h0
      show ((((i.clock bypass (levelsAt g o (env.pads k o).1)).clock bypass (levelsAt g o ((env.pads k o).2.pads (k + 1) o).1)).clock bypass
        (levelsAt g o (((env.pads k o).2.pads (k + 1) o).2.pads (k + 1 + 1) o).1)), (((env.pads k o).2.pads (k + 1) o).2.pads (k + 1 + 1) o).2) = _
      rw [h0]; dsimp only
      rw [h1]; dsimp only
      rw [show k + 1 + 1 = k + 2 from rfl, h2]
      refine Prod.ext ?_ rfl
      show (⟨levelsAt g o p, levelsAt g o p, put bypass (levelsAt g o p) (levelsAt g o p)⟩ : Inlet) = _
      have e : ∀ m v : BitVec 32, put m v v = v := fun m v => by
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        simp only [put, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hj, decide_true, Bool.true_and]
        cases m.getLsbD j <;> cases v.getLsbD j <;> rfl
      rw [e]; rfl
  | n + 1, k, i, h => by
      rw [show n + 1 + 3 = (n + 3) + 1 by omega, List.replicate_succ, arrive]
      have h0 := h 0 (by omega)
      rw [Nat.add_zero] at h0
      rw [h0]
      exact arrive_still n (k + 1) _ fun j hj => by rw [show k + 1 + j = k + (j + 1) by omega]; exact h (j + 1) (by omega)

/-- **What the host reads in a session**, evaluated from the clock in which the machines start. The
stimulus is high until then. -/
theorem onBoard_told {g : GpioCfg} {bypass : BitVec 32} {clock : Inlet → Option Bus → Block → Option Block} {os : List ChipOut} {b : Block} {acts : List Act}
    {s : List (Nat × BitVec 20)} (hs : Rtl.Chip.highUntil (os.length + 323) s = true) :
    (onBoard g bypass clock os b acts (.stimulus s)).map (·.words) =
      told g bypass clock (later acts) (os.length + 323) (.still (levelsAt g (b.ports g) (Corollary.Proofs.UartTx.idlePads (b.ports g)))) b (.stimulus s) [] := by
  have h : arrive g bypass (os ++ List.replicate 323 (b.ports g)) 0 (.still (levelsAt g ⟨0, 0, 0⟩ 0)) (.stimulus s) =
      (.still (levelsAt g (b.ports g) (Corollary.Proofs.UartTx.idlePads (b.ports g))), .stimulus s) := by
    rw [arrive_append, arrive_stimulus]
    exact arrive_still 320 _ _ fun j hj => Prod.ext (Rtl.Chip.pads_high hs (by omega) _) rfl
  unfold onBoard
  dsimp only
  rw [h, board_told, Option.map_map, List.length_append, List.length_replicate]
  congr 1

end Pio
