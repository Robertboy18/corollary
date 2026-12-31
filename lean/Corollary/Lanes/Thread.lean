import Corollary.Lanes.Env

/-!
# When lanes diverge

As long as every lane is at the same place in the program, one packed chip is enough. But data can
steer a program, for example when an I2C controller checks the acknowledge, and then some lanes go
one way and some another. So we follow them separately. A *thread* is a set of lanes, given as a
number with their flags set, together with the chip, the environment and the host that these lanes
are in.

`Thread.cycle` is one clock of a thread. Where a program asks a question about the data (`Query`),
`ask` splits the thread into one for each answer. `settle` puts threads that differ only in their
data back together. `runOver` runs a number of cycles, and `runOver_right` says that in the end
every lane of every thread is where the chip model would be, with the trace that the chip model
would have.
-/

namespace Corollary.Lanes

open Corollary.Proofs

/-! ## The run of one lane -/

/-- What the host does during a run. -/
inductive Host where
  | idle
  /-- Push the next word whenever the TX FIFO of machine `sm` has room (`runFeed`). -/
  | feed (sm : Fin 3) (words : List Word)
  /-- Operations at fixed cycles (`runOps`). -/
  | ops (l : List (Nat × HostOp))

/-- What the host does in a cycle that starts with the chip in state `st`, and the host after it. -/
def Host.next (cycle : Nat) (st : ChipState) : Host → Option HostOp × Host
  | .idle => (none, .idle)
  | .feed sm [] => (none, .feed sm [])
  | .feed sm (w :: ws) =>
      if (st.sm sm).tx.isFull then (none, .feed sm (w :: ws))
      else (some (.write (Reg.txf sm) w), .feed sm ws)
  | .ops l => ((l.find? (·.1 = cycle)).map (·.2), .ops l)

/-- A chip, what is connected to it, and its host. -/
structure World where
  st : ChipState
  env : Env
  host : Host

/-- One cycle: what the chip puts out and the levels at the pads, and the state after it. -/
def World.next (cycle : Nat) (w : World) : (ChipOut × BitVec 20) × World :=
  ((w.st.outputs, (w.env.pads cycle w.st.outputs).1),
    ⟨(w.st.step (w.env.pads cycle w.st.outputs).1 (w.host.next cycle w.st).1).1,
      (w.env.pads cycle w.st.outputs).2, (w.host.next cycle w.st).2⟩)

/-- What the chip puts out and the levels at the pads in the first cycles, and the state after them. -/
def World.run (w : World) : Nat → List (ChipOut × BitVec 20) × World
  | 0 => ([], w)
  | c + 1 => ((w.run c).1 ++ [((w.run c).2.next c).1], ((w.run c).2.next c).2)

/-- `runCollect` is a run with a host that does nothing. -/
theorem runCollect_eq (st : ChipState) (env : Env) (n : Nat) :
    runCollect st env n = (((World.mk st env .idle).run n).1.map (·.1),
      ((World.mk st env .idle).run n).2.st, ((World.mk st env .idle).run n).2.env) := by
  have key : ∀ (w : World) k c st env outs tr, w.run c = (tr, ⟨st, env, .idle⟩) →
      outs.toList = tr.map (·.1) → runCollectAux k c st env outs =
        ((w.run (c + k)).1.map (·.1), (w.run (c + k)).2.st, (w.run (c + k)).2.env) := by
    intro w k
    induction k with
    | zero => intro c st env outs tr h ho; simp [runCollectAux, h, ho]
    | succ k ih =>
        intro c st env outs tr h ho
        rw [show c + (k + 1) = (c + 1) + k by omega, runCollectAux]
        exact ih (c + 1) _ _ _ (tr ++ [(st.outputs, (env.pads c st.outputs).1)])
          (by simp only [World.run, h]; rfl) (by simp [ho])
  have := key ⟨st, env, .idle⟩ n 0 st env #[] [] rfl rfl
  rwa [Nat.zero_add] at this

/-- `runFeed` is a run with a host that pushes words as there's room. -/
theorem runFeed_eq (st : ChipState) (sm : Fin 3) (words : List Word) (env : Env) (n : Nat) :
    runFeed st sm words env n = (((World.mk st env (.feed sm words)).run n).1.map (·.1),
      ((World.mk st env (.feed sm words)).run n).2.st, ((World.mk st env (.feed sm words)).run n).2.env) := by
  have key : ∀ (w : World) k c words st env outs tr, w.run c = (tr, ⟨st, env, .feed sm words⟩) →
      outs.toList = tr.map (·.1) → runFeedAux k c sm words st env outs =
        ((w.run (c + k)).1.map (·.1), (w.run (c + k)).2.st, (w.run (c + k)).2.env) := by
    intro w k
    induction k with
    | zero => intro c words st env outs tr h ho; simp [runFeedAux, h, ho]
    | succ k ih =>
        intro c words st env outs tr h ho
        rw [show c + (k + 1) = (c + 1) + k by omega]
        match words with
        | [] =>
            simp only [runFeedAux]
            exact ih (c + 1) _ _ _ _ (tr ++ [(st.outputs, (env.pads c st.outputs).1)])
              (by simp only [World.run, h]; rfl) (by simp [ho])
        | word :: rest =>
            by_cases hf : (st.sm sm).tx.isFull
            · simp only [runFeedAux, hf, ite_true]
              exact ih (c + 1) _ _ _ _ (tr ++ [(st.outputs, (env.pads c st.outputs).1)])
                (by simp only [World.run, h, World.next, Host.next, hf, ite_true]) (by simp [ho])
            · simp only [runFeedAux, hf]
              exact ih (c + 1) _ _ _ _ (tr ++ [(st.outputs, (env.pads c st.outputs).1)])
                (by simp only [World.run, h, World.next, Host.next, hf]; rfl) (by simp [ho])
  have := key ⟨st, env, .feed sm words⟩ n 0 words st env #[] [] rfl rfl
  rwa [Nat.zero_add] at this

/-- `runOps` is a run with a host that acts at fixed cycles. -/
theorem runOps_eq (st : ChipState) (env : Env) (n : Nat) (ops : List (Nat × HostOp)) :
    runOps st env n ops = (((World.mk st env (.ops ops)).run n).1.map (·.1),
      ((World.mk st env (.ops ops)).run n).2.st, ((World.mk st env (.ops ops)).run n).2.env) := by
  have key : ∀ (w : World) k c st env outs tr, w.run c = (tr, ⟨st, env, .ops ops⟩) →
      outs.toList = tr.map (·.1) → runOpsAux k c ops st env outs =
        ((w.run (c + k)).1.map (·.1), (w.run (c + k)).2.st, (w.run (c + k)).2.env) := by
    intro w k
    induction k with
    | zero => intro c st env outs tr h ho; simp [runOpsAux, h, ho]
    | succ k ih =>
        intro c st env outs tr h ho
        rw [show c + (k + 1) = (c + 1) + k by omega, runOpsAux]
        exact ih (c + 1) _ _ _ (tr ++ [(st.outputs, (env.pads c st.outputs).1)])
          (by simp only [World.run, h]; rfl) (by simp [ho])
  have := key ⟨st, env, .ops ops⟩ n 0 st env #[] [] rfl rfl
  rwa [Nat.zero_add] at this

/-! ## Questions -/

/-- The word that `X` has in the lowest lane of `T`. -/
def lowest (X T : Nat) : Nat := force (T - (T &&& (T - 1))) fun p => X / p % 2 ^ 32

/-- The lanes of `T` go on with the word that they have in `X`, those with the same word together.
It tells at most `m` words apart. -/
def askWord {β γ : Type} (u X : Nat) (f : Word → β) (k : Nat → β → List γ) : Nat → Nat → List γ
  | 0, _ => []
  | m + 1, T =>
      force (lowest X T) fun v => force (nz u (X ^^^ (v * u)) &&& T) fun D =>
      if D = 0 then k T (f (BitVec.ofNat 32 v))
      else force (D ^^^ T) fun S => k S (f (BitVec.ofNat 32 v)) ++ askWord u X f k m D

/-- The lanes of `T` go on with the answer that they give, those with the same answer together.
After 32 different words the rest of the lanes are dropped, and `check` fails if one of them was
needed. -/
def ask {β γ : Type} (u T : Nat) (r : Query × (Bool → Word → β)) (k : Nat → β → List γ) : List γ :=
  match r with
  | (.none, f) => k T (f false 0)
  | (.flag L, f) =>
      force (L &&& T) fun A =>
      if A = 0 then k T (f false 0)
      else if A = T then k T (f true 0)
      else force (A ^^^ T) fun B => k A (f true 0) ++ k B (f false 0)
  | (.word X, f) => askWord u X (f false) k 32 T

/-- Every thread that `askWord` makes is for the word that its lanes have. -/
theorem mem_askWord {β γ : Type} {n a : Nat} (ha : a < n) {X : Nat} {f : Word → β} {k : Nat → β → List γ}
    {x : γ} : ∀ {m T : Nat}, x ∈ askWord (ones n) X f k m T →
      ∃ T' w, x ∈ k T' (f w) ∧ (flag T' a = true → flag T a = true ∧ get 32 X a = w)
  | 0, _, h => by simp [askWord] at h
  | m + 1, T, h => by
      have hv : lowest X T < 2 ^ 32 := by rw [lowest, force_eq]; exact Nat.mod_lt _ (by decide)
      have hz : flag T a = true → flag (nz (ones n) (X ^^^ (lowest X T * ones n)) &&& T) a = false →
          get 32 X a = BitVec.ofNat 32 (lowest X T) := by
        intro hT hD
        rw [flag_and, hT, Bool.and_true, flag_nz ha, get_xor] at hD
        have hr : get 32 (lowest X T * ones n) a = BitVec.ofNat 32 (lowest X T) := by
          have := get_rep (n := n) (by decide : 32 ≤ 64) ha (BitVec.ofNat 32 (lowest X T))
          rwa [rep, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at this
        rw [hr] at hD
        have h0 : get 32 X a ^^^ BitVec.ofNat 32 (lowest X T) = 0 := by simpa using hD
        have := congrArg (· ^^^ BitVec.ofNat 32 (lowest X T)) h0
        simpa [BitVec.xor_assoc] using this
      simp only [askWord, force_eq] at h
      split at h
      · rename_i h0
        exact ⟨T, _, h, fun hT => ⟨hT, hz hT (by rw [h0]; simp [flag])⟩⟩
      · rcases List.mem_append.mp h with h | h
        · refine ⟨_, _, h, fun hT => ?_⟩
          rw [flag_xor, flag_and] at hT
          have hTa : flag T a = true := by
            cases hf : flag T a
            · simp [hf] at hT
            · rfl
          exact ⟨hTa, hz hTa (by rw [flag_and]; simpa [hTa] using hT)⟩
        · obtain ⟨T', w, h1, h2⟩ := mem_askWord ha h
          exact ⟨T', w, h1, fun hT => ⟨by have := (h2 hT).1; rw [flag_and] at this; simp_all, (h2 hT).2⟩⟩

/-- Every thread that `ask` makes is for the answer that its lanes give. -/
theorem mem_ask {β γ : Type} {n a : Nat} (ha : a < n) {T : Nat} {r : Query × (Bool → Word → β)}
    {k : Nat → β → List γ} {x : γ} (h : x ∈ ask (ones n) T r k) :
    ∃ T' b w, x ∈ k T' (r.2 b w) ∧ (flag T' a = true → flag T a = true ∧ r.1.Holds a b w) := by
  match r with
  | (.none, f) => exact ⟨T, false, 0, h, fun hT => ⟨hT, trivial⟩⟩
  | (.word X, f) =>
      obtain ⟨T', w, h1, h2⟩ := mem_askWord ha h
      exact ⟨T', false, w, h1, h2⟩
  | (.flag L, f) =>
      simp only [ask, force_eq] at h
      split at h
      · rename_i h0
        refine ⟨T, false, 0, h, fun hT => ⟨hT, ?_⟩⟩
        have : flag (L &&& T) a = false := by rw [h0]; simp [flag]
        show flag L a = false
        simpa [hT] using this
      · split at h
        · rename_i _ h1
          refine ⟨T, true, 0, h, fun hT => ⟨hT, ?_⟩⟩
          have : flag (L &&& T) a = true := by rw [h1]; exact hT
          show flag L a = true
          simpa [hT] using this
        · rcases List.mem_append.mp h with h | h
          · refine ⟨_, true, 0, h, fun hT => ?_⟩
            simp only [flag_and, Bool.and_eq_true] at hT
            exact ⟨hT.2, hT.1⟩
          · refine ⟨_, false, 0, h, fun hT => ?_⟩
            simp only [flag_xor, flag_and] at hT
            cases hf : flag T a <;> cases hL : flag L a <;> simp_all [Query.Holds]

/-! ## The host -/

/-- What the host does during a run, in every lane. -/
inductive Hosts where
  | idle
  | feed (sm : Fin 3) (words : List Nat)
  | ops (l : List (Nat × HostAct))

/-- The host of lane `a`. -/
def Hosts.at (a : Nat) : Hosts → Host
  | .idle => .idle
  | .feed sm words => .feed sm (words.map (get 32 · a))
  | .ops l => .ops (l.map fun x => (x.1, x.2.at a))

/-- `Host.next` in every lane. -/
def Hosts.next (cycle : Nat) (c : Chip) : Hosts → Option HostAct × Hosts
  | .idle => (none, .idle)
  | .feed sm [] => (none, .feed sm [])
  | .feed sm (X :: Xs) =>
      if (c.mach sm).tx.length ≥ fifoDepth then (none, .feed sm (X :: Xs)) else (some (.push sm X), .feed sm Xs)
  | .ops l => ((l.find? (·.1 = cycle)).map (·.2), .ops l)

/-- Machine `i` of the chip in a lane is that lane of machine `i`. -/
theorem Chip.sm_at (F : ChipState) (c : Chip) (i : Fin 3) (a : Nat) : (c.at F a).sm i = (c.mach i).at a := by
  obtain ⟨m0, m1, m2, sh, s1, s2⟩ := c
  match i with
  | 0 | 1 | 2 => rfl

/-- In a lane, the host does what that lane's host does. -/
theorem Hosts.next_at (F : ChipState) (cycle : Nat) (c : Chip) (a : Nat) (h : Hosts) :
    (h.at a).next cycle (c.at F a) = ((h.next cycle c).1.map (HostAct.at a), (h.next cycle c).2.at a) := by
  match h with
  | .idle => rfl
  | .feed sm [] => rfl
  | .feed sm (X :: Xs) =>
      have hf : ((c.mach sm).at a).tx.isFull = decide ((c.mach sm).tx.length ≥ fifoDepth) := by
        simp [Fifo.isFull, Mach.at]
      simp only [Hosts.at, List.map_cons, Host.next, Hosts.next, Chip.sm_at, hf]
      by_cases hc : (c.mach sm).tx.length ≥ fifoDepth
      · simp [hc]
      · simp [hc, HostAct.at]
  | .ops l =>
      simp only [Hosts.at, Host.next, Hosts.next, List.find?_map, Option.map_map]
      rfl

/-! ## Threads -/

/-- A set of lanes, and what state they are in. -/
structure Thread where
  lanes : Nat
  chip : Chip
  peer : Peer
  host : Hosts

/-- The state of lane `a`. -/
def Thread.at (F : ChipState) (sched : Nat → List (Nat × BitVec 20)) (t : Thread) (a : Nat) : World :=
  ⟨t.chip.at F a, t.peer.at sched a, t.host.at a⟩

/-- `k c`, with every field of the chip computed first. -/
def Chip.norm {β : Type _} (c : Chip) (k : Chip → β) : β :=
  match c with
  | ⟨m0, m1, m2, sh, s1, s2⟩ =>
      m0.norm fun m0 => m1.norm fun m1 => m2.norm fun m2 => sh.norm fun sh => force s1 fun s1 => force s2 fun s2 =>
      k ⟨m0, m1, m2, sh, s1, s2⟩

/-- `Chip.norm` doesn't change the value. -/
@[simp] theorem Chip.norm_eq {β : Type _} (c : Chip) (k : Chip → β) : c.norm k = k c := by
  cases c; simp [Chip.norm]

/-- `k (c.act o)`. If there is something to do, the chip is computed first. -/
def Chip.actThen {β : Type _} (c : Chip) (o : Option HostAct) (k : Chip → β) : β :=
  match o with
  | none => k c
  | some o => (c.act (some o)).norm k

/-- `Chip.actThen` doesn't change the value. -/
@[simp] theorem Chip.actThen_eq {β : Type _} (c : Chip) (o : Option HostAct) (k : Chip → β) :
    c.actThen o k = k (c.act o) := by
  cases o <;> simp [Chip.actThen, Chip.act]

/-- One clock of the chip in the lanes `T`, with the levels `P` at the pads and the host's action
`o`: the groups of lanes that it splits into, each with its chip after the clock. -/
def Chip.step (u : Nat) (F : ChipState) (prog : List Instr) (T P : Nat) (o : Option HostAct) (c : Chip) :
    List (Nat × Chip) :=
  force (c.view u F) fun V =>
  ask u T (c.clock u F prog V 0) fun T c =>
  ask u T (c.clock u F prog V 1) fun T c =>
  ask u T (c.clock u F prog V 2) fun T c =>
  c.actThen o fun c => [(T, c.shift P)]

/-- In every lane of every group, `Chip.step` does what `ChipState.step` does. -/
theorem Chip.step_at {n a : Nat} (ha : a < n) (F : ChipState) {T P : Nat} {o : Option HostAct} {c : Chip}
    {x : Nat × Chip} (hx : x ∈ c.step (ones n) F (program F) T P o) (hl : flag x.1 a = true) :
    flag T a = true ∧ x.2.at F a = ((c.at F a).step (get 20 P a) (o.map (HostAct.at a))).1 := by
  simp only [Chip.step, force_eq, Chip.actThen_eq] at hx
  obtain ⟨T2, b2, w2, hx, h2⟩ := mem_ask ha hx
  obtain ⟨T3, b3, w3, hx, h3⟩ := mem_ask ha hx
  obtain ⟨T4, b4, w4, hx, h4⟩ := mem_ask ha hx
  obtain rfl := List.mem_singleton.mp hx
  have h4 := h4 hl
  have h3 := h3 h4.1
  have h2 := h2 h3.1
  refine ⟨h2.1, ?_⟩
  have hv := Chip.view_at ha F c
  have c0 := Chip.clock_at ha F _ (by decide : 0 < 3) _ h2.2
  have c1 := Chip.clock_at ha F _ (by decide : 1 < 3) _ h3.2
  have c2 := Chip.clock_at ha F _ (by decide : 2 < 3) _ h4.2
  rw [step_eq_clocks]
  · rw [Chip.shift_at, Chip.act_at, c2, c1, c0, hv]
  · intro r
    cases o with
    | none => simp
    | some o => cases o <;> simp [HostAct.at]

/-- One clock of a thread: the threads that it becomes, each with what the chip put out and the
levels at the pads. `E` has the levels of a stimulus. -/
def Thread.cycle (u : Nat) (F : ChipState) (prog : List Instr) (E cycle : Nat) (t : Thread) :
    List (Thread × Nat × Nat) :=
  force (t.chip.outs u F) fun X =>
  ask u t.lanes (t.peer.step u E X) fun T q =>
  force q.1 fun P =>
  (t.chip.step u F prog T P (t.host.next cycle t.chip).1).map fun x =>
    (⟨x.1, x.2, q.2, (t.host.next cycle t.chip).2⟩, X, P)

/-- **One clock.** In every lane of every thread that comes out, the row is that lane's and the
state is that lane's next state. -/
theorem Thread.cycle_at {n a : Nat} (ha : a < n) (F : ChipState) (sched : Nat → List (Nat × BitVec 20))
    (E cycle : Nat) (hE : get 20 E a = extAt (sched a) cycle) (t : Thread) {x : Thread × Nat × Nat}
    (hx : x ∈ t.cycle (ones n) F (program F) E cycle) (hl : flag x.1.lanes a = true) :
    flag t.lanes a = true ∧
      (t.at F sched a).next cycle = ((outAt x.2.1 a, get 20 x.2.2 a), x.1.at F sched a) := by
  simp only [Thread.cycle, force_eq] at hx
  obtain ⟨T1, b1, w1, hx, h1⟩ := mem_ask ha hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  obtain ⟨h2, h3⟩ := Chip.step_at ha F hy hl
  have h1 := h1 h2
  refine ⟨h1.1, ?_⟩
  have ho := Chip.outs_at ha F t.chip
  have hp := Peer.step_at ha sched E _ cycle t.peer hE h1.2
  have hh := Hosts.next_at F cycle t.chip a t.host
  simp only [ho] at hp ⊢
  simp only [World.next, Thread.at, ← hp, hh, h3]

/-! ## Cycles in which no machine executes -/

/-- Machine `s`, on or off, after `m` cycles in which it executes nothing. -/
def Mach.wait (en : Bool) (m : Nat) (s : Mach) : Mach := if en then { s with divCount := s.divCount - m } else s

/-- For how many cycles machine `s` executes nothing, up to `r`. -/
def Mach.rest (en : Bool) (s : Mach) (r : Nat) : Nat :=
  if s.hostExec then 0 else if en then (if r ≤ s.divCount then r else s.divCount) else r

/-- No machine of the chip executes in the next `m` cycles. -/
def Chip.Rests (F : ChipState) (m : Nat) (c : Chip) : Prop :=
  ∀ i < 3, (c.mach i).hostExec = false ∧ (F.enabled.getLsbD i = true → m ≤ (c.mach i).divCount)

/-- The chip `m` cycles later if no machine executes, with `P` and `Q` in the synchronizer. -/
def Chip.wait (F : ChipState) (P Q m : Nat) (c : Chip) : Chip :=
  match c with
  | ⟨m0, m1, m2, sh, _, _⟩ =>
      ⟨m0.wait (F.enabled.getLsbD 0) m, m1.wait (F.enabled.getLsbD 1) m, m2.wait (F.enabled.getLsbD 2) m, sh, P, Q⟩

/-- `k r'`, where `r'` is for how many cycles no machine of the chip executes, up to `r`. -/
def Chip.rest {β : Type _} (F : ChipState) (c : Chip) (r : Nat) (k : Nat → β) : β :=
  match c with
  | ⟨m0, m1, m2, _, _, _⟩ =>
      force (m0.rest (F.enabled.getLsbD 0) r) fun r => force (m1.rest (F.enabled.getLsbD 1) r) fun r =>
      force (m2.rest (F.enabled.getLsbD 2) r) k

/-- `Mach.rest` gives a number of cycles, at most `r`, in which the machine executes nothing: no
instruction from the host waits, and if the machine is on, its clock divider counts at least that
long. -/
theorem Mach.rest_spec (en : Bool) (s : Mach) (r : Nat) : s.rest en r ≤ r ∧
    (1 ≤ s.rest en r → s.hostExec = false ∧ (en = true → s.rest en r ≤ s.divCount)) := by
  rw [Mach.rest]
  cases s.hostExec <;> cases en <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> (try split) <;> simp <;> omega

/-- `Chip.rest` goes on with a number of cycles, at most `r`, in which no machine of the chip
executes. -/
theorem Chip.rest_spec {β : Type _} (F : ChipState) (c : Chip) (r : Nat) :
    ∃ r' ≤ r, (∀ k : Nat → β, c.rest F r k = k r') ∧ (1 ≤ r' → c.Rests F r') := by
  obtain ⟨m0, m1, m2, sh, s1, s2⟩ := c
  obtain ⟨a0, b0⟩ := Mach.rest_spec (F.enabled.getLsbD 0) m0 r
  obtain ⟨a1, b1⟩ := Mach.rest_spec (F.enabled.getLsbD 1) m1 (m0.rest (F.enabled.getLsbD 0) r)
  obtain ⟨a2, b2⟩ := Mach.rest_spec (F.enabled.getLsbD 2) m2 (m1.rest (F.enabled.getLsbD 1) (m0.rest (F.enabled.getLsbD 0) r))
  refine ⟨_, Nat.le_trans a2 (Nat.le_trans a1 a0), fun k => by simp only [Chip.rest, force_eq], fun h i hi => ?_⟩
  have b2 := b2 h
  have b1 := b1 (Nat.le_trans h a2)
  have b0 := b0 (Nat.le_trans h (Nat.le_trans a2 a1))
  match i, hi with
  | 0, _ => exact ⟨b0.1, fun e => Nat.le_trans (Nat.le_trans a2 a1) (b0.2 e)⟩
  | 1, _ => exact ⟨b1.1, fun e => Nat.le_trans a2 (b1.2 e)⟩
  | 2, _ => exact b2

/-- Waiting `m` cycles and then `l` is waiting `m + l`. -/
theorem Mach.wait_wait (en : Bool) (m l : Nat) (s : Mach) : (s.wait en m).wait en l = s.wait en (m + l) := by
  cases en <;> simp [Mach.wait, Nat.sub_sub]

/-- For the chip too, waiting `m` cycles and then `l` is waiting `m + l`. -/
theorem Chip.wait_wait (F : ChipState) (P Q P' Q' m l : Nat) (c : Chip) :
    (c.wait F P Q m).wait F P' Q' l = c.wait F P' Q' (m + l) := by
  simp [Chip.wait, Mach.wait_wait]

/-- If nothing executes for `m + l` cycles, then after `m` of them nothing executes for `l` more. -/
theorem Chip.Rests.wait {F : ChipState} {m l : Nat} {c : Chip} (h : c.Rests F (m + l)) (P Q : Nat) :
    (c.wait F P Q m).Rests F l := by
  intro i hi
  have := h i hi
  match i, hi with
  | 0, _ | 1, _ | 2, _ =>
    simp only [Chip.wait, Chip.mach, Mach.wait] at this ⊢
    refine ⟨by split <;> exact this.1, fun e => ?_⟩
    have := this.2 e
    simp only [e, ite_true]
    omega

/-- Putting a machine back where it was changes nothing. -/
theorem Chip.put_mach (c : Chip) {i : Nat} (hi : i < 3) : c.put i (c.mach i) c.sh = c := by
  match i, hi with
  | 0, _ | 1, _ | 2, _ => rfl

/-- A machine that rests asks nothing, and its divider counts down. -/
theorem ask_clock_rest (u : Nat) (F : ChipState) (prog : List Instr) (V T : Nat) {i : Nat} (hi : i < 3) {c : Chip}
    {γ : Type} (k : Nat → Chip → List γ) (h : (c.mach i).hostExec = false)
    (hd : F.enabled.getLsbD i = true → 1 ≤ (c.mach i).divCount) :
    ask u T (c.clock u F prog V i) k = k T (c.put i ((c.mach i).wait (F.enabled.getLsbD i) 1) c.sh) := by
  rw [Chip.clock]
  cases e : F.enabled.getLsbD i
  · simp only [h, Bool.or_self, Bool.false_eq_true, ite_false, ask, Mach.wait, Chip.put_mach c hi]
  · have : ¬ (c.mach i).divCount = 0 := by have := hd e; omega
    simp only [h, Bool.or_true, ite_true, Lanes.clock, this, decide_false, Bool.and_false, Bool.or_self,
      Bool.false_eq_true, ite_false, ask, Mach.norm_eq, Pins.norm_eq, Mach.wait]

/-- A chip that rests only counts down its dividers and shifts the synchronizer. -/
theorem Chip.step_rest (u : Nat) (F : ChipState) (prog : List Instr) (T P : Nat) {c : Chip} (h : c.Rests F 1) :
    c.step u F prog T P none = [(T, c.wait F P c.sync1 1)] := by
  obtain ⟨m0, m1, m2, sh, s1, s2⟩ := c
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  simp only [Chip.step, force_eq, Chip.actThen_eq, Chip.act]
  refine (ask_clock_rest u F prog _ T (by decide : 0 < 3) _ h0.1 h0.2).trans ?_
  refine (ask_clock_rest u F prog _ T (by decide : 1 < 3) (c := ⟨m0.wait _ 1, m1, m2, sh, s1, s2⟩) _ h1.1 h1.2).trans ?_
  exact ask_clock_rest u F prog _ T (by decide : 2 < 3) (c := ⟨m0.wait _ 1, m1.wait _ 1, m2, sh, s1, s2⟩) _ h2.1 h2.2

/-- Whether the host does nothing while the chip `c` rests. -/
def Hosts.rests (c : Chip) : Hosts → Bool
  | .idle => true
  | .feed _ [] => true
  | .feed sm (_ :: _) => decide ((c.mach sm).tx.length ≥ fifoDepth)
  | .ops l => l.isEmpty

/-- A host that rests does nothing in any of these cycles. -/
theorem Hosts.next_rest {c : Chip} {h : Hosts} (hr : h.rests c = true) (F : ChipState) (P Q m cycle : Nat) :
    h.next cycle (c.wait F P Q m) = (none, h) := by
  match h with
  | .idle => rfl
  | .feed _ [] => rfl
  | .feed sm (X :: Xs) =>
      have : ((c.wait F P Q m).mach sm).tx = (c.mach sm).tx := by
        obtain ⟨m0, m1, m2, sh, s1, s2⟩ := c
        match sm with
        | 0 => simp only [Chip.wait, Chip.mach, Mach.wait]; cases F.enabled.getLsbD 0 <;> rfl
        | 1 => simp only [Chip.wait, Chip.mach, Mach.wait]; cases F.enabled.getLsbD 1 <;> rfl
        | 2 => simp only [Chip.wait, Chip.mach, Mach.wait]; cases F.enabled.getLsbD 2 <;> rfl
      simp only [Hosts.rests, decide_eq_true_eq] at hr
      simp [Hosts.next, this, hr]
  | .ops l =>
      simp only [Hosts.rests, List.isEmpty_iff] at hr
      subst hr; rfl

/-- While the chip rests, what it puts out stays the same. -/
theorem Chip.outs_wait (u : Nat) (F : ChipState) (P Q m : Nat) (c : Chip) : (c.wait F P Q m).outs u F = c.outs u F := by
  cases c; rfl

/-- Waiting for no cycles changes nothing. -/
theorem Chip.wait_zero (F : ChipState) (c : Chip) : c.wait F c.sync1 c.sync2 0 = c := by
  obtain ⟨m0, m1, m2, sh, s1, s2⟩ := c
  simp [Chip.wait, Mach.wait]

/-- **Cycles in which no machine executes.** If the first of them leaves the environment as it is,
then so do the others, and all of them put out the same and have the same levels at the pads. So a
run can do them in one step. -/
theorem Thread.wait_at {n a : Nat} (ha : a < n) (F : ChipState) (sched : Nat → List (Nat × BitVec 20))
    (E c0 : Nat) (t : Thread) {x : Thread × Nat × Nat} (hx : x ∈ t.cycle (ones n) F (program F) E c0)
    (hl : flag x.1.lanes a = true) {m : Nat} (hr : t.chip.Rests F m) (hh : t.host.rests t.chip = true)
    (hp : t.peer = x.1.peer) (hE : ∀ j < m, get 20 E a = extAt (sched a) (c0 + j)) {w : World}
    {tr : List (ChipOut × BitVec 20)} (hw : w.run c0 = (tr, t.at F sched a)) :
    flag t.lanes a = true ∧ ∀ j < m, w.run (c0 + (j + 1)) =
      (tr ++ List.replicate (j + 1) (outAt x.2.1 a, get 20 x.2.2 a),
        ⟨(t.chip.wait F x.2.2 (if j = 0 then t.chip.sync1 else x.2.2) (j + 1)).at F a, t.peer.at sched a, t.host.at a⟩) := by
  simp only [Thread.cycle, force_eq] at hx
  obtain ⟨T1, b1, w1, hx, h1⟩ := mem_ask ha hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  have h1' := h1 (Chip.step_at ha F hy hl).1
  refine ⟨h1'.1, ?_⟩
  simp only at hp ⊢
  have hs := fun cyc h => Peer.step_at ha sched E (t.chip.outs (ones n) F) cyc t.peer h h1'.2
  simp only [← hp] at hs
  generalize ((t.peer.step (ones n) E (t.chip.outs (ones n) F)).2 b1 w1).1 = P at hs ⊢
  -- one cycle from a chip with the outputs of `t`
  have step : ∀ (d : Chip) (cyc : Nat), d.Rests F 1 → d.outs (ones n) F = t.chip.outs (ones n) F →
      t.host.next cyc d = (none, t.host) → get 20 E a = extAt (sched a) cyc →
      (World.mk (d.at F a) (t.peer.at sched a) (t.host.at a)).next cyc =
        ((outAt (t.chip.outs (ones n) F) a, get 20 P a),
          ⟨(d.wait F P d.sync1 1).at F a, t.peer.at sched a, t.host.at a⟩) := by
    intro d cyc hd ho hn he
    have ho' := Chip.outs_at ha F d
    rw [ho] at ho'
    have hn' := Hosts.next_at F cyc d a t.host
    rw [hn] at hn'
    have hst := (Chip.step_at (T := ones n) (P := P) (o := none) (c := d) ha F
      (x := (ones n, d.wait F P d.sync1 1)) (by rw [Chip.step_rest _ _ _ _ _ hd]; exact List.mem_singleton.mpr rfl)
      (flag_ones ha)).2
    simp only [Option.map_none] at hst hn'
    simp only [World.next, hn', ← ho', ← hs cyc he, hst]
  have rest : ∀ j < m, ∀ P Q, (t.chip.wait F P Q j).Rests F 1 := fun j hj P Q =>
    Chip.Rests.wait (fun i hi => ⟨(hr i hi).1, fun e => Nat.le_trans (by omega) ((hr i hi).2 e)⟩) P Q
  intro j
  induction j with
  | zero =>
      intro hj
      have h0 := rest 0 hj t.chip.sync1 t.chip.sync2
      rw [Chip.wait_zero] at h0
      have := step t.chip c0 h0 rfl
        (by have := Hosts.next_rest hh F t.chip.sync1 t.chip.sync2 0 c0; rwa [Chip.wait_zero] at this) (hE 0 hj)
      rw [show c0 + (0 + 1) = c0 + 1 from rfl, World.run, hw]
      simp only [Thread.at, this, ite_true]
      rfl
  | succ j ih =>
      intro hj
      have := step (t.chip.wait F P (if j = 0 then t.chip.sync1 else P) (j + 1)) (c0 + (j + 1)) (rest (j + 1) hj _ _)
        (Chip.outs_wait _ _ _ _ _ _) (Hosts.next_rest hh F _ _ _ _) (hE (j + 1) hj)
      rw [show c0 + (j + 1 + 1) = c0 + (j + 1) + 1 from rfl, World.run, ih (by omega)]
      simp only [this, Chip.wait_wait]
      rw [List.replicate_succ' (n := j + 1), ← List.append_assoc]
      rfl

/-- While the chip rests, a clock of the thread leaves the host alone and only makes the chip wait. -/
theorem Thread.cycle_rest {n a : Nat} (ha : a < n) (F : ChipState) (prog : List Instr) (E cycle : Nat) {t : Thread}
    (hr : t.chip.Rests F 1) (hh : t.host.rests t.chip = true) {x : Thread × Nat × Nat}
    (hx : x ∈ t.cycle (ones n) F prog E cycle) :
    x.1.chip = t.chip.wait F x.2.2 t.chip.sync1 1 ∧ x.1.host = t.host := by
  have hn := Hosts.next_rest hh F t.chip.sync1 t.chip.sync2 0 cycle
  rw [Chip.wait_zero] at hn
  simp only [Thread.cycle, force_eq, hn] at hx
  obtain ⟨T1, b1, w1, hx, -⟩ := mem_ask ha hx
  rw [Chip.step_rest _ _ _ _ _ hr] at hx
  obtain rfl := List.mem_singleton.mp hx
  exact ⟨rfl, rfl⟩

/-! ## The trace

The trace is a list of rows `(k, X, P)`: for `k` cycles the chip puts out `X` and the pads have the
levels `P`. The last row comes first. -/

/-- One number for all lanes, from one for each thread. -/
def combine (u : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (T, X) :: l => (X &&& fill u T (2 ^ 64 - 1)) ||| combine u l

/-- In a lane, the combined number is the one of the thread that the lane is in. -/
theorem field_combine {n a w i : Nat} (ha : a < n) (hi : i + w ≤ 64) {v : BitVec w} :
    ∀ l : List (Nat × Nat), (∀ x ∈ l, flag x.1 a = true → field w x.2 a i = v) →
      (∃ x ∈ l, flag x.1 a = true) → field w (combine (ones n) l) a i = v := by
  intro l h he
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have hb : ∀ x ∈ l, flag x.1 a = true → x.2.testBit (64 * a + (i + j)) = v.getLsbD j := by
    intro x hx hf
    rw [← h x hx hf, getLsbD_field]; simp only [hj, decide_true, Bool.true_and]
  have key : ∀ l : List (Nat × Nat), (combine (ones n) l).testBit (64 * a + (i + j)) =
      l.any fun x => flag x.1 a && x.2.testBit (64 * a + (i + j)) := by
    intro l
    induction l with
    | nil => simp [combine]
    | cons x l ih =>
        rw [combine, Nat.testBit_or, Nat.testBit_and, testBit_fill (by decide) _ (by omega), ih,
          Nat.testBit_two_pow_sub_one, List.any_cons]
        simp [ha, show i + j < 64 by omega, Bool.and_comm]
  rw [getLsbD_field, key]
  simp only [hj, decide_true, Bool.true_and]
  obtain ⟨x, hx, hf⟩ := he
  cases hv : v.getLsbD j with
  | true => exact List.any_eq_true.mpr ⟨x, hx, by rw [hb x hx hf, hf, hv]; rfl⟩
  | false =>
      apply List.any_eq_false.mpr
      intro y hy
      cases hg : flag y.1 a
      · simp
      · simp [hb y hy hg, hv]

/-- What the chip puts out and the levels at the pads in a cycle, in every lane. -/
def row (u : Nat) : List (Thread × Nat × Nat) → Nat × Nat
  | [(_, X, P)] => (X, P)
  | l => (combine u (l.map fun x => (x.1.lanes, x.2.1)), combine u (l.map fun x => (x.1.lanes, x.2.2)))

/-- The word in a lane is the field that starts at bit 0. -/
theorem get_eq_field (w X a : Nat) : get w X a = field w X a 0 := rfl

/-- In a lane, the row is the one of the thread that the lane is in. -/
theorem row_at {n a : Nat} (ha : a < n) {v : ChipOut × BitVec 20} (l : List (Thread × Nat × Nat))
    (h : ∀ x ∈ l, flag x.1.lanes a = true → (outAt x.2.1 a, get 20 x.2.2 a) = v)
    (he : ∃ x ∈ l, flag x.1.lanes a = true) :
    (outAt (row (ones n) l).1 a, get 20 (row (ones n) l).2 a) = v := by
  have gen : (outAt (combine (ones n) (l.map fun x => (x.1.lanes, x.2.1))) a,
      get 20 (combine (ones n) (l.map fun x => (x.1.lanes, x.2.2))) a) = v := by
    have he' : ∀ f : Nat × Nat → Nat, ∃ y ∈ l.map (fun x => (x.1.lanes, f x.2)), flag y.1 a = true := by
      intro f
      obtain ⟨x, hx, hf⟩ := he
      exact ⟨_, List.mem_map_of_mem hx, hf⟩
    have hm : ∀ (f : Nat × Nat → Nat) {w i : Nat} {c : BitVec w},
        (∀ x ∈ l, flag x.1.lanes a = true → field w (f x.2) a i = c) →
        ∀ y ∈ l.map (fun x => (x.1.lanes, f x.2)), flag y.1 a = true → field w y.2 a i = c := by
      intro f w i c hc y hy hf
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact hc x hx hf
    obtain ⟨⟨o1, o2, o3⟩, p⟩ := v
    simp only [outAt, get_eq_field, Prod.mk.injEq, ChipOut.mk.injEq] at h ⊢
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · exact field_combine ha (by decide) _ (hm (·.1) fun x hx hf => (h x hx hf).1.1) (he' (·.1))
    · exact field_combine ha (by decide) _ (hm (·.1) fun x hx hf => (h x hx hf).1.2.1) (he' (·.1))
    · exact field_combine ha (by decide) _ (hm (·.1) fun x hx hf => (h x hx hf).1.2.2) (he' (·.1))
    · exact field_combine ha (by decide) _ (hm (·.2) fun x hx hf => (h x hx hf).2) (he' (·.2))
  match l, h, he, gen with
  | [], _, _, gen => exact gen
  | [x], h, he, _ =>
      obtain ⟨y, hy, hf⟩ := he
      obtain rfl := List.mem_singleton.mp hy
      exact h _ hy hf
  | _ :: _ :: _, _, _, gen => exact gen

/-- `k R'`, where `R'` is the trace `R` with `m` more cycles. -/
def addRow {β : Type _} (m X P : Nat) (R : List (Nat × Nat × Nat)) (k : List (Nat × Nat × Nat) → β) : β :=
  match R with
  | [] => k [(m, X, P)]
  | (c, X', P') :: R =>
      if X = X' then if P = P' then force (c + m) fun c => k ((c, X', P') :: R) else k ((m, X, P) :: (c, X', P') :: R)
      else k ((m, X, P) :: (c, X', P') :: R)

/-- `k` copies of `x` for every `(k, x)`: a trace written out cycle by cycle. -/
def expand {α : Type _} (l : List (Nat × α)) : List α := l.flatMap fun x => List.replicate x.1 x.2

/-- The rows of lane `a`, the first one first. -/
def laneRows (R : List (Nat × Nat × Nat)) (a : Nat) : List (Nat × ChipOut × BitVec 20) :=
  R.map fun x => (x.1, outAt x.2.1 a, get 20 x.2.2 a)

/-- In every lane, `addRow` adds `m` cycles to the end of the trace. -/
theorem addRow_at {β : Type _} (m X P : Nat) (R : List (Nat × Nat × Nat)) :
    ∃ R', (∀ k : List (Nat × Nat × Nat) → β, addRow m X P R k = k R') ∧ ∀ a, expand (laneRows R'.reverse a) =
      expand (laneRows R.reverse a) ++ List.replicate m (outAt X a, get 20 P a) := by
  have new : ∀ R : List (Nat × Nat × Nat), ∀ a, expand (laneRows ((m, X, P) :: R).reverse a) =
      expand (laneRows R.reverse a) ++ List.replicate m (outAt X a, get 20 P a) := by
    intro R a; simp [expand, laneRows]
  match R with
  | [] => exact ⟨_, fun _ => rfl, new []⟩
  | (c, X', P') :: R =>
      by_cases h1 : X = X'
      · by_cases h2 : P = P'
        · subst h1 h2
          refine ⟨(c + m, X, P) :: R, fun k => by simp [addRow], fun a => ?_⟩
          simp [expand, laneRows, ← List.replicate_append_replicate]
        · exact ⟨_, fun k => by rw [addRow, ite_eq_left h1, ite_eq_right h2], new _⟩
      · exact ⟨_, fun k => by rw [addRow, ite_eq_right h1], new _⟩

/-! ## Joining threads -/

section Join

variable {n a : Nat}

/-- Whether two machines differ only in their data, if at all. -/
def Mach.same (s t : Mach) : Bool :=
  s.pc == t.pc && s.delay == t.delay && s.divCount == t.divCount && s.isrCnt == t.isrCnt &&
    s.osrCnt == t.osrCnt && s.execPending == t.execPending && s.hostExec == t.hostExec &&
    s.irqSetDone == t.irqSetDone && s.stalled == t.stalled && s.tx.length == t.tx.length &&
    s.rx.length == t.rx.length && s.txOver == t.txOver && s.rxUnder == t.rxUnder &&
    s.rxStall == t.rxStall && s.txStall == t.txStall

/-- The machine with the data of `s` in the lanes of `A` and of `t` in the lanes of `B`. -/
def Mach.join (A B : Nat) (s t : Mach) : Mach :=
  { s with x := pick A B s.x t.x, y := pick A B s.y t.y, isr := pick A B s.isr t.isr
           osr := pick A B s.osr t.osr, crc := pick A B s.crc t.crc
           tx := List.zipWith (pick A B) s.tx t.tx, rx := List.zipWith (pick A B) s.rx t.rx }

/-- In a lane, the joined machine is one of the two. -/
theorem Mach.join_at (ha : a < n) (T : Nat) {s t : Mach} (h : s.same t = true) :
    (s.join (lanesOf (ones n) T) (lanesOf (ones n) (T ^^^ ones n)) t).at a =
      if flag T a then s.at a else t.at a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, tx, rx, _, _, _, _, _, _⟩ := s
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, tx', rx', _, _, _, _, _, _⟩ := t
  simp only [Mach.same, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, htx⟩, hrx⟩, h12⟩, h13⟩, h14⟩, h15⟩ := h
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h12 h13 h14 h15
  simp only [Mach.join, Mach.at, get_pick ha T (by decide : 32 ≤ 64), map_get_pick (by decide : 32 ≤ 64) ha T _ _ htx,
    map_get_pick (by decide : 32 ≤ 64) ha T _ _ hrx]
  cases flag T a <;> rfl

/-- Whether two chips differ only in their data, if at all. -/
def Chip.same (c d : Chip) : Bool :=
  c.m0.same d.m0 && c.m1.same d.m1 && c.m2.same d.m2 && c.sh.irq == d.sh.irq

/-- The chip with the data of `c` in the lanes of `A` and of `d` in the lanes of `B`. -/
def Chip.join (A B : Nat) (c d : Chip) : Chip :=
  { m0 := c.m0.join A B d.m0, m1 := c.m1.join A B d.m1, m2 := c.m2.join A B d.m2
    sh := { out := pick A B c.sh.out d.sh.out, dir := pick A B c.sh.dir d.sh.dir, irq := c.sh.irq }
    sync1 := pick A B c.sync1 d.sync1, sync2 := pick A B c.sync2 d.sync2 }

/-- In a lane, the joined chip is one of the two. -/
theorem Chip.join_at (ha : a < n) (F : ChipState) (T : Nat) {c d : Chip} (h : c.same d = true) :
    (c.join (lanesOf (ones n) T) (lanesOf (ones n) (T ^^^ ones n)) d).at F a =
      if flag T a then c.at F a else d.at F a := by
  simp only [Chip.same, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  simp only [Chip.at, Chip.join, Mach.join_at ha T h0, Mach.join_at ha T h1, Mach.join_at ha T h2, Pins.at,
    get_pick ha T (by decide : 32 ≤ 64), get_pick ha T (by decide : 20 ≤ 64), h3]
  cases flag T a <;> rfl

/-- Whether two host operations are equal in every lane. -/
def HostAct.same : HostAct → HostAct → Bool
  | .push sm X, .push sm' X' => sm == sm' && X == X'
  | .exec sm w, .exec sm' w' => sm == sm' && w == w'
  | _, _ => false

/-- Two host actions that `same` calls the same are equal. -/
theorem HostAct.eq_of_same {x y : HostAct} (h : x.same y = true) : x = y := by
  cases x <;> cases y <;> simp_all [HostAct.same]

/-- Whether two schedules are equal. -/
def sameOps : List (Nat × HostAct) → List (Nat × HostAct) → Bool
  | [], [] => true
  | x :: l, y :: l' => x.1 == y.1 && x.2.same y.2 && sameOps l l'
  | _, _ => false

/-- Two schedules that `sameOps` calls the same are equal. -/
theorem eq_of_sameOps : ∀ {l l' : List (Nat × HostAct)}, sameOps l l' = true → l = l'
  | [], [], _ => rfl
  | x :: l, y :: l', h => by
      simp only [sameOps, Bool.and_eq_true, beq_iff_eq] at h
      rw [Prod.ext h.1.1 (HostAct.eq_of_same h.1.2), eq_of_sameOps h.2]

/-- Whether two hosts differ only in their data, if at all. Actions at fixed cycles have to be
equal, and in threads that come from one thread they are. -/
def Hosts.same : Hosts → Hosts → Bool
  | .idle, .idle => true
  | .feed sm ws, .feed sm' ws' => sm == sm' && ws.length == ws'.length
  | .ops l, .ops l' => sameOps l l'
  | _, _ => false

/-- The host with the data of `h` in the lanes of `A` and of `g` in the lanes of `B`. -/
def Hosts.join (A B : Nat) (h g : Hosts) : Hosts :=
  match h, g with
  | .feed sm ws, .feed _ ws' => .feed sm (List.zipWith (pick A B) ws ws')
  | h, _ => h

/-- In a lane, the joined host is one of the two. -/
theorem Hosts.join_at (ha : a < n) (T : Nat) {h g : Hosts} (hs : h.same g = true) :
    (h.join (lanesOf (ones n) T) (lanesOf (ones n) (T ^^^ ones n)) g).at a = if flag T a then h.at a else g.at a := by
  match h, g with
  | .idle, .idle => simp [Hosts.join, Hosts.at]
  | .feed sm ws, .feed sm' ws' =>
      simp only [Hosts.same, Bool.and_eq_true, beq_iff_eq] at hs
      obtain ⟨rfl, hl⟩ := hs
      simp only [Hosts.join, Hosts.at, map_get_pick (by decide : 32 ≤ 64) ha T _ _ hl]
      cases flag T a <;> rfl
  | .ops l, .ops l' =>
      obtain rfl := eq_of_sameOps (show sameOps l l' = true from hs)
      simp [Hosts.join, Hosts.at]

/-- Whether two threads differ only in their data, if at all. -/
def Thread.same (s t : Thread) : Bool := s.chip.same t.chip && s.peer.same t.peer && s.host.same t.host

/-- Two threads as one, which has the lanes of both. -/
def Thread.join (u : Nat) (s t : Thread) : Thread :=
  let A := lanesOf u s.lanes
  let B := lanesOf u (s.lanes ^^^ u)
  ⟨s.lanes ||| t.lanes, s.chip.join A B t.chip, s.peer.join A B t.peer, s.host.join A B t.host⟩

/-- In a lane, the joined thread is one of the two. -/
theorem Thread.join_at (ha : a < n) (F : ChipState) (sched : Nat → List (Nat × BitVec 20)) {s t : Thread}
    (h : s.same t = true) :
    (s.join (ones n) t).at F sched a = if flag s.lanes a then s.at F sched a else t.at F sched a := by
  simp only [Thread.same, Bool.and_eq_true] at h
  simp only [Thread.at, Thread.join, Chip.join_at ha F _ h.1.1, Peer.join_at ha sched s.lanes h.1.2, Hosts.join_at ha _ h.2]
  cases flag s.lanes a <;> rfl

/-- `k t`, with the chip, the environment and the lanes of `t` computed first. -/
def Thread.norm {β : Type _} (t : Thread) (k : Thread → β) : β :=
  match t with
  | ⟨T, c, p, h⟩ => force T fun T => c.norm fun c => p.norm fun p => k ⟨T, c, p, h⟩

/-- `Thread.norm` doesn't change the value. -/
@[simp] theorem Thread.norm_eq {β : Type _} (t : Thread) (k : Thread → β) : t.norm k = k t := by
  cases t; simp [Thread.norm]

/-- `k h`, with it computed first which kind of host `h` is. -/
def Hosts.norm {β : Type _} (h : Hosts) (k : Hosts → β) : β :=
  match h with
  | .idle => k .idle
  | .feed sm ws => k (.feed sm ws)
  | .ops l => k (.ops l)

/-- `Hosts.norm` doesn't change the value. -/
@[simp] theorem Hosts.norm_eq {β : Type _} (h : Hosts) (k : Hosts → β) : h.norm k = k h := by
  cases h <;> rfl

/-- `k t` for a thread that comes from `Thread.cycle`. The fields of its chip are computed already,
so only the structure around them is left to do. -/
def Thread.open {β : Type _} (t : Thread) (k : Thread → β) : β :=
  match t with
  | ⟨T, c, p, h⟩ =>
      match c with
      | ⟨m0, m1, m2, sh, s1, s2⟩ =>
          force T fun T => p.norm fun p => h.norm fun h => k ⟨T, ⟨m0, m1, m2, sh, s1, s2⟩, p, h⟩

/-- `Thread.open` doesn't change the value. -/
@[simp] theorem Thread.open_eq {β : Type _} (t : Thread) (k : Thread → β) : t.open k = k t := by
  obtain ⟨T, ⟨m0, m1, m2, sh, s1, s2⟩, p, h⟩ := t
  simp [Thread.open]

/-- `t` joined with the first thread that differs from it only in the data, or put last if there's
none. -/
def insert {β : Type _} (u : Nat) (t : Thread) : List Thread → (List Thread → β) → β
  | [], k => k [t]
  | s :: l, k =>
      match s.same t with
      | true => (s.join u t).norm fun s => k (s :: l)
      | false => insert u t l fun l => k (s :: l)

/-- Every lane is still in the same state afterwards. -/
theorem insert_at (ha : a < n) (F : ChipState) (sched : Nat → List (Nat × BitVec 20)) {β : Type _} (t : Thread) :
    ∀ (l : List Thread) (k : List Thread → β), ∃ l', insert (ones n) t l k = k l' ∧
      ∀ x ∈ l', flag x.lanes a = true → ∃ y ∈ t :: l, flag y.lanes a = true ∧ x.at F sched a = y.at F sched a
  | [], k => ⟨[t], rfl, fun x hx hf => ⟨x, by simpa using hx, hf, rfl⟩⟩
  | s :: l, k => by
      rw [insert]
      split
      · rename_i hs
        refine ⟨_, Thread.norm_eq _ _, fun x hx hf => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · rw [Thread.join_at ha F sched hs]
          cases hl : flag s.lanes a
          · refine ⟨t, by simp, ?_, by simp⟩
            simpa [Thread.join, hl] using hf
          · exact ⟨s, by simp, hl, by simp⟩
        · exact ⟨x, by simp [hx], hf, rfl⟩
      · obtain ⟨l', h1, h2⟩ := insert_at ha F sched t l fun l => k (s :: l)
        refine ⟨_, h1, fun x hx hf => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨x, by simp, hf, rfl⟩
        · obtain ⟨y, hy, h3⟩ := h2 x hx hf
          refine ⟨y, ?_, h3⟩
          rcases List.mem_cons.mp hy with rfl | hy <;> simp [*]

/-- The threads after a cycle, put together where they differ only in the data. -/
def settle {β : Type _} (u : Nat) : List (Thread × Nat × Nat) → List Thread → (List Thread → β) → β
  | [], acc, k => k acc
  | x :: l, acc, k => x.1.open fun t => insert u t acc fun acc => settle u l acc k

/-- Every lane is still in the same state afterwards. -/
theorem settle_at (ha : a < n) (F : ChipState) (sched : Nat → List (Nat × BitVec 20)) {β : Type _} :
    ∀ (l : List (Thread × Nat × Nat)) (acc : List Thread) (k : List Thread → β),
      ∃ l', settle (ones n) l acc k = k l' ∧ ∀ x ∈ l', flag x.lanes a = true →
        ∃ y, (y ∈ acc ∨ ∃ z ∈ l, y = z.1) ∧ flag y.lanes a = true ∧ x.at F sched a = y.at F sched a
  | [], acc, k => ⟨acc, rfl, fun x hx hf => ⟨x, .inl hx, hf, rfl⟩⟩
  | x :: l, acc, k => by
      obtain ⟨acc', h1, h2⟩ := insert_at ha F sched x.1 acc fun acc => settle (ones n) l acc k
      obtain ⟨l', h3, h4⟩ := settle_at ha F sched l acc' k
      refine ⟨l', by rw [settle, Thread.open_eq, h1, h3], fun y hy hf => ?_⟩
      obtain ⟨z, hz, h5, h6⟩ := h4 y hy hf
      rcases hz with hz | ⟨z', hz', rfl⟩
      · obtain ⟨w, hw, h7, h8⟩ := h2 z hz h5
        rcases List.mem_cons.mp hw with rfl | hw
        · exact ⟨_, .inr ⟨x, by simp, rfl⟩, h7, h6.trans h8⟩
        · exact ⟨w, .inl hw, h7, h6.trans h8⟩
      · exact ⟨_, .inr ⟨z', by simp [hz'], rfl⟩, h5, h6⟩

end Join

/-! ## Runs -/

/-- `k r'`, where `r'` is for how many cycles no machine of any thread executes, up to `r`. It stops
looking at 1, because then there's nothing to gain. -/
def restAll {β : Type _} (F : ChipState) : List Thread → Nat → (Nat → β) → β
  | [], r, k => k r
  | t :: l, r, k => if r ≤ 1 then k r else t.chip.rest F r fun r => restAll F l r k

/-- `restAll` goes on with a number of cycles, at most `r`. If it's at least 2, no machine of any
thread executes in these cycles. -/
theorem restAll_spec {β : Type _} (F : ChipState) : ∀ (l : List Thread) (r : Nat),
    ∃ r' ≤ r, (∀ k : Nat → β, restAll F l r k = k r') ∧ (2 ≤ r' → ∀ t ∈ l, t.chip.Rests F r')
  | [], r => ⟨r, Nat.le_refl r, fun _ => rfl, fun _ _ h => by simp at h⟩
  | t :: l, r => by
      by_cases h1 : r ≤ 1
      · exact ⟨r, Nat.le_refl r, fun k => by rw [restAll, ite_eq_left h1], fun h => by omega⟩
      · obtain ⟨r1, h2, h3, h4⟩ := Chip.rest_spec (β := β) F t.chip r
        obtain ⟨r2, h5, h6, h7⟩ := restAll_spec (β := β) F l r1
        refine ⟨r2, Nat.le_trans h5 h2, fun k => by rw [restAll, ite_eq_right h1, h3, h6], fun h => ?_⟩
        · intro t' ht'
          rcases List.mem_cons.mp ht' with rfl | ht'
          · exact fun i hi => ⟨(h4 (by omega) i hi).1, fun e => Nat.le_trans h5 ((h4 (by omega) i hi).2 e)⟩
          · exact h7 h t' ht'

/-- Whether the environment and the host of every thread stay as they are in this cycle, if no
machine executes. -/
def quiet (u : Nat) (F : ChipState) (prog : List Instr) (E c : Nat) (ts : List Thread) : Bool :=
  ts.all fun t => t.host.rests t.chip && (t.cycle u F prog E c).all fun x => t.peer.isSame x.1.peer

/-- The threads of `l` after `m` more cycles in which no machine executes. -/
def waited (F : ChipState) (m : Nat) (l : List (Thread × Nat × Nat)) : List (Thread × Nat × Nat) :=
  l.map fun x => (⟨x.1.lanes, x.1.chip.wait F x.2.2 x.2.2 m, x.1.peer, x.1.host⟩, x.2)

/-- `k (waited F m l)`, with the chips computed first. -/
def waitAll {β : Type _} (F : ChipState) (m : Nat) : List (Thread × Nat × Nat) → (List (Thread × Nat × Nat) → β) → β
  | [], k => k []
  | (⟨T, c, p, h⟩, X, P) :: l, k =>
      (c.wait F P P m).norm fun c => waitAll F m l fun l => k ((⟨T, c, p, h⟩, X, P) :: l)

/-- `waitAll` doesn't change the value. -/
@[simp] theorem waitAll_eq {β : Type _} (F : ChipState) (m : Nat) :
    ∀ (l : List (Thread × Nat × Nat)) (k : List (Thread × Nat × Nat) → β), waitAll F m l k = k (waited F m l)
  | [], _ => rfl
  | (⟨T, c, p, h⟩, X, P) :: l, k => by simp [waitAll, waitAll_eq F m l, waited]

/-- `k` cycles from cycle `c` on with the levels `E` from outside, of which the first `s` are done
already. `R` is the trace so far. Cycles in which no machine executes and nothing else changes are
done together. -/
def runFor {β : Type _} (u : Nat) (F : ChipState) (prog : List Instr) (E : Nat) : Nat → Nat → Nat → List Thread →
    List (Nat × Nat × Nat) → (List Thread → List (Nat × Nat × Nat) → β) → β
  | 0, _, _, ts, R, K => K ts R
  | k + 1, s + 1, c, ts, R, K => runFor u F prog E k s c ts R K
  | k + 1, 0, c, ts, R, K =>
      let next := ts.flatMap (Thread.cycle u F prog E c)
      force (row u next).1 fun X => force (row u next).2 fun P =>
      restAll F ts (k + 1) fun r =>
      match decide (2 ≤ r) && quiet u F prog E c ts with
      | true =>
          addRow r X P R fun R => force (r - 1) fun s => waitAll F s next fun next => settle u next [] fun ts =>
          force (c + r) fun c => runFor u F prog E k s c ts R K
      | false =>
          addRow 1 X P R fun R => settle u next [] fun ts =>
          force (c + 1) fun c => runFor u F prog E k 0 c ts R K

/-- A run over stretches `(k, E)`: for `k` cycles the levels from outside are `E`. -/
def runOver {β : Type _} (u : Nat) (F : ChipState) (prog : List Instr) : List (Nat × Nat) → Nat → List Thread →
    List (Nat × Nat × Nat) → (List Thread → List (Nat × Nat × Nat) → β) → β
  | [], _, ts, R, K => K ts R
  | (k, E) :: segs, c, ts, R, K =>
      force E fun E => runFor u F prog E k 0 c ts R fun ts R => force (c + k) fun c => runOver u F prog segs c ts R K

/-- After `c` cycles of the run from `w`, the trace and every thread that lane `a` is in are right. -/
def Right (F : ChipState) (sched : Nat → List (Nat × BitVec 20)) (a : Nat) (w : World) (c : Nat)
    (ts : List Thread) (R : List (Nat × Nat × Nat)) : Prop :=
  ∀ t ∈ ts, flag t.lanes a = true → w.run c = (expand (laneRows R.reverse a), t.at F sched a)

/-- The threads and the trace after a cycle, or after `m` equal ones, are right if the rows are. -/
theorem right_of_rows {n a : Nat} (ha : a < n) {F : ChipState} {sched : Nat → List (Nat × BitVec 20)} {w : World} {c m : Nat}
    {R R' : List (Nat × Nat × Nat)} {next next' : List (Thread × Nat × Nat)} {ts' : List Thread} {v : ChipOut × BitVec 20}
    (h : ∀ y ∈ next', flag y.1.lanes a = true → (∃ x ∈ next, flag x.1.lanes a = true) ∧
      w.run (c + m) = (expand (laneRows R.reverse a) ++ List.replicate m v, y.1.at F sched a))
    (hv : ∀ x ∈ next, flag x.1.lanes a = true → (outAt x.2.1 a, get 20 x.2.2 a) = v)
    (hR : ∀ a, expand (laneRows R'.reverse a) = expand (laneRows R.reverse a) ++
      List.replicate m (outAt (row (ones n) next).1 a, get 20 (row (ones n) next).2 a))
    (hs : ∀ x ∈ ts', flag x.lanes a = true → ∃ y, (y ∈ ([] : List Thread) ∨ ∃ z ∈ next', y = z.1) ∧ flag y.lanes a = true ∧
      x.at F sched a = y.at F sched a) : Right F sched a w (c + m) ts' R' := by
  intro t ht hf
  obtain ⟨y, hy, h5, h6⟩ := hs t ht hf
  rcases hy with hy | ⟨z, hz, rfl⟩
  · simp at hy
  · obtain ⟨h9, h10⟩ := h z hz h5
    rw [h10, hR, row_at ha next hv h9, h6]

/-- If the threads and the trace are right before `runFor`, they are right after it. -/
theorem runFor_right {n a : Nat} (ha : a < n) (F : ChipState) (sched : Nat → List (Nat × BitVec 20)) (w : World)
    (E : Nat) {β : Type _} (K : List Thread → List (Nat × Nat × Nat) → β) :
    ∀ (k s c : Nat) (ts : List Thread) (R : List (Nat × Nat × Nat)), s ≤ k →
      ∃ ts' R', runFor (ones n) F (program F) E k s c ts R K = K ts' R' ∧
        (Right F sched a w c ts R → (∀ j < k - s, get 20 E a = extAt (sched a) (c + j)) →
          Right F sched a w (c + (k - s)) ts' R')
  | 0, s, c, ts, R, _ => ⟨ts, R, by rw [runFor], fun h _ => by simpa using h⟩
  | k + 1, s + 1, c, ts, R, hs => by
      obtain ⟨ts', R', h1, h2⟩ := runFor_right ha F sched w E K k s c ts R (by omega)
      refine ⟨ts', R', by rw [runFor, h1], ?_⟩
      rwa [Nat.add_sub_add_right]
  | k + 1, 0, c, ts, R, _ => by
      simp only [runFor, force_eq]
      obtain ⟨r, hr, h1, h2⟩ := restAll_spec (β := β) F ts (k + 1)
      rw [h1]
      -- the row of lane `a` in this cycle
      have row1 : Right F sched a w c ts R → get 20 E a = extAt (sched a) c →
          ∀ x ∈ ts.flatMap (Thread.cycle (ones n) F (program F) E c), flag x.1.lanes a = true →
            w.run c = (expand (laneRows R.reverse a), (w.run c).2) ∧
            (w.run c).2.next c = ((outAt x.2.1 a, get 20 x.2.2 a), x.1.at F sched a) := by
        intro h hE x hx hf
        obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hx
        obtain ⟨h5, h6⟩ := Thread.cycle_at ha F sched E c hE t hx hf
        rw [h t ht h5]
        exact ⟨rfl, h6⟩
      split
      · -- `r` cycles in which no machine executes
        rename_i hq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
        obtain ⟨hr2, hq⟩ := hq
        obtain ⟨R', h3, h4⟩ := addRow_at (β := β) r (row (ones n) (ts.flatMap (Thread.cycle (ones n) F (program F) E c))).1
          (row (ones n) (ts.flatMap (Thread.cycle (ones n) F (program F) E c))).2 R
        simp only [h3, waitAll_eq]
        obtain ⟨ts', h5, h6⟩ := settle_at ha F sched (waited F (r - 1) (ts.flatMap (Thread.cycle (ones n) F (program F) E c))) []
          fun ts => runFor (ones n) F (program F) E k (r - 1) (c + r) ts R' K
        obtain ⟨ts'', R'', h7, h8⟩ := runFor_right ha F sched w E K k (r - 1) (c + r) ts' R' (by omega)
        refine ⟨ts'', R'', by rw [h5, h7], fun h hE => ?_⟩
        rw [show c + (k + 1 - 0) = c + r + (k - (r - 1)) by omega]
        refine h8 (right_of_rows ha (v := ((w.run c).2.next c).1) (next := ts.flatMap (Thread.cycle (ones n) F (program F) E c))
          ?_ (fun x hx hf => by rw [(row1 h (hE 0 (by omega)) x hx hf).2]) h4 h6)
          fun j hj => by rw [show c + r + j = c + (r + j) by omega]; exact hE (r + j) (by omega)
        intro y hy hf
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
        refine ⟨⟨x, hx, hf⟩, ?_⟩
        have hrow := (row1 h (hE 0 (by omega)) x hx hf).2
        obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp hx
        have hqt := List.all_eq_true.mp hq t ht
        rw [Bool.and_eq_true] at hqt
        have hp := Peer.eq_of_isSame (List.all_eq_true.mp hqt.2 x hxt)
        have hrest := h2 hr2 t ht
        obtain ⟨hc, hh⟩ := Thread.cycle_rest ha F (program F) E c
          (fun i hi => ⟨(hrest i hi).1, fun e => Nat.le_trans (by omega) ((hrest i hi).2 e)⟩) hqt.1 hxt
        have hlt := (Thread.cycle_at ha F sched E c (hE 0 (by omega)) t hxt hf).1
        have := (Thread.wait_at ha F sched E c t hxt hf hrest hqt.1 hp (fun j hj => hE j (by omega)) (h t ht hlt)).2
          (r - 1) (by omega)
        rw [show c + r = c + (r - 1 + 1) by omega, this, hrow, ite_eq_right (show ¬ r - 1 = 0 by omega),
          show r - 1 + 1 = r by omega]
        simp only [Thread.at, hc, hh, ← hp, Chip.wait_wait, show 1 + (r - 1) = r by omega]
      · -- one cycle
        obtain ⟨R', h3, h4⟩ := addRow_at (β := β) 1 (row (ones n) (ts.flatMap (Thread.cycle (ones n) F (program F) E c))).1
          (row (ones n) (ts.flatMap (Thread.cycle (ones n) F (program F) E c))).2 R
        simp only [h3]
        obtain ⟨ts', h5, h6⟩ := settle_at ha F sched (ts.flatMap (Thread.cycle (ones n) F (program F) E c)) [] fun ts =>
          runFor (ones n) F (program F) E k 0 (c + 1) ts R' K
        obtain ⟨ts'', R'', h7, h8⟩ := runFor_right ha F sched w E K k 0 (c + 1) ts' R' (by omega)
        refine ⟨ts'', R'', by rw [h5, h7], fun h hE => ?_⟩
        rw [show c + (k + 1 - 0) = c + 1 + (k - 0) by omega]
        refine h8 (right_of_rows ha (v := ((w.run c).2.next c).1) (next := ts.flatMap (Thread.cycle (ones n) F (program F) E c))
          ?_ (fun x hx hf => by rw [(row1 h (hE 0 (by omega)) x hx hf).2]) h4 h6)
          fun j hj => by rw [show c + 1 + j = c + (1 + j) by omega]; exact hE (1 + j) (by omega)
        intro y hy hf
        obtain ⟨h9, h10⟩ := row1 h (hE 0 (by omega)) y hy hf
        refine ⟨⟨y, hy, hf⟩, ?_⟩
        rw [World.run, h9, h10]
        rfl

/-- In lane `a` the stretches give the levels of the schedule, from cycle `c` on. -/
def Fits (s : List (Nat × BitVec 20)) (a : Nat) : Nat → List (Nat × Nat) → Prop
  | _, [] => True
  | c, (k, E) :: segs => (∀ j < k, get 20 E a = extAt s (c + j)) ∧ Fits s a (c + k) segs

/-- How many cycles that is. -/
def cycles {α : Type _} (segs : List (Nat × α)) : Nat := segs.foldr (fun x c => x.1 + c) 0

/-- **If the threads and the trace are right before `runOver`, they are right after it**, as long as
the stretches fit the lane's schedule. -/
theorem runOver_right {n a : Nat} (ha : a < n) (F : ChipState) (sched : Nat → List (Nat × BitVec 20)) (w : World)
    {β : Type _} (K : List Thread → List (Nat × Nat × Nat) → β) :
    ∀ (segs : List (Nat × Nat)) (c : Nat) (ts : List Thread) (R : List (Nat × Nat × Nat)),
      ∃ ts' R', runOver (ones n) F (program F) segs c ts R K = K ts' R' ∧
        (Right F sched a w c ts R → Fits (sched a) a c segs → Right F sched a w (c + cycles segs) ts' R')
  | [], c, ts, R => ⟨ts, R, rfl, fun h _ => h⟩
  | (k, E) :: segs, c, ts, R => by
      simp only [runOver, force_eq]
      obtain ⟨ts', R', h1, h2⟩ := runFor_right ha F sched w E
        (fun ts R => runOver (ones n) F (program F) segs (c + k) ts R K) k 0 c ts R (Nat.zero_le k)
      obtain ⟨ts'', R'', h3, h4⟩ := runOver_right ha F sched w K segs (c + k) ts' R'
      refine ⟨ts'', R'', by rw [h1, h3], fun h hf => ?_⟩
      have : c + cycles ((k, E) :: segs) = c + k + cycles segs := by simp [cycles]; omega
      rw [this]
      exact h4 (h2 h hf.1) hf.2

end Corollary.Lanes
