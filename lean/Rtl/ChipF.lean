import Rtl.ChipE
import Corollary.Proofs.Harness
set_option linter.all false

/-!
# Applying protocol proofs to Verilog

The theorems in `Corollary.Proofs` run the model in a few ways: by itself (`runCollect`), with host
operations at fixed clocks (`runOps`), or with a host that keeps a FIFO filled (`runFeed`). This
file shows that each of these runs is also a run of the Verilog. It starts from a reset instead of a
loaded chip, and `boot` is what the host has to write first.
-/

namespace Rtl.Chip
open Corollary Corollary.Proofs Corollary.Programs

/-- `runCollect` of the protocol proofs is `runM` without host operations. -/
theorem collect_eq : ∀ (n k : Nat) (st : ChipState) (env : Env) (outs : Array ChipOut),
    runCollectAux n k st env outs =
      (outs.toList ++ (runM (fun _ => none) n k st env).1, (runM (fun _ => none) n k st env).2)
  | 0, _, _, _, _ => by simp [runCollectAux, runM]
  | n + 1, k, st, env, outs => by
      unfold runCollectAux runM; dsimp only
      rw [collect_eq n (k + 1)]; simp

/-- `runOps` is `runM` with the operations at their clocks. -/
theorem ops_eq (ops : List (Nat × HostOp)) : ∀ (n k : Nat) (st : ChipState) (env : Env) (outs : Array ChipOut),
    runOpsAux n k ops st env outs =
      (outs.toList ++ (runM (fun k => (ops.find? (·.1 = k)).map (·.2)) n k st env).1,
        (runM (fun k => (ops.find? (·.1 = k)).map (·.2)) n k st env).2)
  | 0, _, _, _, _ => by simp [runOpsAux, runM]
  | n + 1, k, st, env, outs => by
      unfold runOpsAux runM; dsimp only
      rw [ops_eq ops n (k + 1)]; simp

/-- **Every trace that a protocol theorem is about is also the Verilog's trace.** `c` are registers
that hold the state that the run starts from. -/
theorem rtl_collect (c : Regs) (st : ChipState) (h : Holds c st) (x : Nat → Rest) (env : Env) (n : Nat) :
    (runR (fun _ => none) x n 0 c env).1 = (runCollect st env n).1 := by
  rw [runCollect, collect_eq, (run_eq _ x n 0 c st env h).1]; simp

/-- **Every trace with host operations at fixed clocks is also the Verilog's trace.** `c` are
registers that hold the state that the run starts from. -/
theorem rtl_ops (c : Regs) (st : ChipState) (h : Holds c st) (x : Nat → Rest) (env : Env) (n : Nat) (ops : List (Nat × HostOp)) :
    (runR (fun k => (ops.find? (·.1 = k)).map (·.2)) x n 0 c env).1 = (runOps st env n ops).1 := by
  rw [runOps, ops_eq, (run_eq _ x n 0 c st env h).1]; simp

/-! ## From reset -/

/-- The registers after a reset and one clock for each entry of `ops`, which is a host operation or
none, with all pads high. -/
def bootR (x : Rest) (ops : List (Option HostOp)) : Regs :=
  ops.foldl (fun c op => stepR (extOf (BitVec.allOnes 20) op x) c) resetR
/-- The model after a reset and one clock for each entry of `ops`, with all pads high. -/
def bootM (ops : List (Option HostOp)) : ChipState :=
  ops.foldl (fun st op => (st.step (BitVec.allOnes 20) op).1) {}

/-- After a reset and the clocks of `ops`, the registers hold the model's state. -/
theorem boot_holds (x : Rest) (ops : List (Option HostOp)) : Holds (bootR x ops) (bootM ops) := by
  have : ∀ (ops : List (Option HostOp)) (c : Regs) (st : ChipState), Holds c st →
      Holds (ops.foldl (fun c op => stepR (extOf (BitVec.allOnes 20) op x) c) c)
        (ops.foldl (fun st op => (st.step (BitVec.allOnes 20) op).1) st) := by
    intro ops; induction ops with
    | nil => intro c st h; exact h
    | cons op ops ih => intro c st h; exact ih _ _ (step_holds c st h _ op x)
  exact this ops _ _ holds_reset

/-- What the host does before a run: load `fw` on machine `sm`, wait one clock, put `words` into its
TX FIFO, switch it on. -/
def boot (sm : Nat) (fw : Firmware) (words : List Word) : List (Option HostOp) :=
  (loadOps sm fw).map some ++ [none] ++ words.map (fun w => some (.write (Reg.txf sm) w)) ++
    [some (.write Reg.ctrl (BitVec.ofNat 32 (1 <<< sm)))]

/-- A reset, the host's work `ops`, and then `n` clocks in a loop with `env`: the output pins in
each of them, and the registers and the environment at the end. -/
def fromReset (ops : List (Option HostOp)) (x : Rest) (y : Nat → Rest) (env : Env) (n : Nat) : List ChipOut × Regs × Env :=
  runR (fun _ => none) y n 0 (bootR x ops) env

/-- The words in the RX FIFO of machine `k`, read off the registers. -/
def rxOfR (c : Regs) (k : Nat) : List Word := ((absR c).sm k).rx.data

/-- If `ops` bring the model to the state `st`, the Verilog's run after a reset is the model's run
from `st`. The output pins are the same on every clock, and at the end so are the words in the RX
FIFOs, the interrupt flags and the environment. -/
theorem fromReset_eq (ops : List (Option HostOp)) (st : ChipState) (hb : bootM ops = st) (x : Rest) (y : Nat → Rest)
    (env : Env) (n : Nat) :
    (fromReset ops x y env n).1 = (runCollect st env n).1 ∧
    (∀ k, rxOfR (fromReset ops x y env n).2.1 k = ((runCollect st env n).2.1.sm k).rx.data) ∧
    (fromReset ops x y env n).2.1.top.ch_irq_0 = (runCollect st env n).2.1.shared.irq ∧
    (fromReset ops x y env n).2.2 = (runCollect st env n).2.2 := by
  subst hb
  have h := run_eq (fun _ => none) y n 0 _ _ env (boot_holds x ops)
  have e : runCollect (bootM ops) env n = (runM (fun _ => none) n 0 (bootM ops) env) := by
    rw [runCollect, collect_eq]; simp
  rw [e]
  exact ⟨h.1, fun k => by unfold rxOfR fromReset; rw [sm_eq h.2.1], irq_holds h.2.1, h.2.2⟩

/-! ## A host that keeps a TX FIFO filled -/

/-- The TX FIFO of machine `k` is full, as the host reads it in FSTAT. -/
def txFull (c : Regs) (k : Nat) : Bool := ((absR c).sm k).tx.isFull

/-- `runFeed` of the protocol proofs, for the Verilog. In every clock in which the TX FIFO isn't
full, the host writes its next word. -/
def feedR (y : Nat → Rest) (sm : Nat) : Nat → Nat → List Word → Regs → Env → List ChipOut × Regs × Env
  | 0, _, _, c, env => ([], c, env)
  | n + 1, k, words, c, env =>
      let p := env.pads k (outR c)
      let q := match words with
        | w :: rest => if txFull c sm then (none, words) else (some (HostOp.write (Reg.txf sm) w), rest)
        | [] => (none, [])
      let r := feedR y sm n (k + 1) q.2 (stepR (extOf p.1 q.1 (y k)) c) p.2
      (outR c :: r.1, r.2)

/-- The Verilog's run is the model's. -/
theorem feed_eq (y : Nat → Rest) (sm : Nat) : ∀ (n k : Nat) (words : List Word) (c : Regs) (st : ChipState) (env : Env)
    (outs : Array ChipOut), Holds c st →
    (runFeedAux n k sm words st env outs).1 = outs.toList ++ (feedR y sm n k words c env).1 ∧
    Holds (feedR y sm n k words c env).2.1 (runFeedAux n k sm words st env outs).2.1 ∧
    (runFeedAux n k sm words st env outs).2.2 = (feedR y sm n k words c env).2.2
  | 0, _, _, _, _, _, _, h => ⟨by simp [runFeedAux, feedR], h, rfl⟩
  | n + 1, k, words, c, st, env, outs, h => by
      have ho := outputs_eq c st h
      have hf : txFull c sm = (st.sm sm).tx.isFull := by unfold txFull; rw [sm_eq h]
      have go := fun words op => feed_eq y sm n (k + 1) words _ _ (env.pads k st.outputs).2 (outs.push st.outputs)
        (step_holds c st h (env.pads k st.outputs).1 op (y k))
      unfold runFeedAux feedR; dsimp only
      rw [ho, hf]
      cases words with
      | nil =>
          have ih := go [] none
          exact ⟨by rw [ih.1]; simp, ih.2.1, ih.2.2⟩
      | cons w rest =>
          by_cases hq : (st.sm sm).tx.isFull = true
          · have ih := go (w :: rest) none
            simp only [hq, if_true]
            exact ⟨by rw [ih.1]; simp, ih.2.1, ih.2.2⟩
          · have ih := go rest (some (HostOp.write (Reg.txf sm) w))
            simp only [hq, if_false, Bool.false_eq_true]
            exact ⟨by rw [ih.1]; simp, ih.2.1, ih.2.2⟩

/-- A reset, the host's work `ops`, and then `n` clocks in which the host feeds `words` to machine
`sm`. -/
def fedFromReset (ops : List (Option HostOp)) (x : Rest) (y : Nat → Rest) (sm : Nat) (words : List Word) (env : Env) (n : Nat) :
    List ChipOut × Regs × Env := feedR y sm n 0 words (bootR x ops) env

/-- `fromReset_eq` for the runs of `fedFromReset`. -/
theorem fedFromReset_eq (ops : List (Option HostOp)) (st : ChipState) (hb : bootM ops = st) (x : Rest) (y : Nat → Rest)
    (sm : Nat) (words : List Word) (env : Env) (n : Nat) :
    (fedFromReset ops x y sm words env n).1 = (runFeed st sm words env n).1 ∧
    (∀ k, rxOfR (fedFromReset ops x y sm words env n).2.1 k = ((runFeed st sm words env n).2.1.sm k).rx.data) ∧
    (fedFromReset ops x y sm words env n).2.1.top.ch_irq_0 = (runFeed st sm words env n).2.1.shared.irq ∧
    (fedFromReset ops x y sm words env n).2.2 = (runFeed st sm words env n).2.2 := by
  subst hb
  have h := feed_eq y sm n 0 words _ _ env #[] (boot_holds x ops)
  unfold runFeed fedFromReset
  exact ⟨by rw [h.1]; simp, fun k => by unfold rxOfR; rw [sm_eq h.2.1], irq_holds h.2.1, h.2.2.symm⟩

end Rtl.Chip
