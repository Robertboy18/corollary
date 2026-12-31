import Rtl.ChipM
import Corollary.Lanes.Trace
import Corollary.Proofs.UartStream

/-!
# From the model to the pins

Loading a program over SPI takes thousands of clocks. Can we skip repeating that work for every
input? The machines stay off during setup, and none of the host instructions here read pins.
`chipBoot` computes setup one write at a time. `chipBoot_blind` shows why the pin inputs don’t matter.

`onPins_run` puts the two halves together. For a load at the SPI pins of the Verilog and clocks of
rest after it, the output pins are those of the load and then those of the model's run `runOps` from
the loaded chip with its machine on. The FIFOs, the interrupt flags and the connected device at the
end are those of that run too. So a theorem of `Corollary.Proofs` about such a run is a theorem
about the RTL pins.
-/

namespace Rtl.Chip
open Corollary Corollary.Proofs Corollary.Programs

/-! ## Operations that don't look at the pads -/

/-- The chip with the levels `s1` and `s2` in its input synchronizer. -/
def withSync (s1 s2 : BitVec 20) (st : ChipState) : ChipState := { st with sync1 := s1, sync2 := s2 }

/-- What is connected to a chip that shows the outputs `os` from clock `k` on: the pads of the last
clock, the pads of the clock before it, and the environment after both. `x` is the same before clock
`k`. -/
def beside : List ChipOut → Nat → BitVec 20 × BitVec 20 × Env → BitVec 20 × BitVec 20 × Env
  | [], _, x => x
  | o :: os, k, x => beside os (k + 1) ((x.2.2.pads k o).1, x.1, (x.2.2.pads k o).2)

/-- What is connected to the chip sees the outputs `a ++ b` as `a` and then `b`. -/
theorem beside_append : ∀ (a b : List ChipOut) (k : Nat) (x : BitVec 20 × BitVec 20 × Env),
    beside (a ++ b) k x = beside b (k + a.length) (beside a k x)
  | [], _, _, _ => rfl
  | o :: a, b, k, x => by
      rw [List.cons_append, beside, beside_append a b, beside, List.length_cons, show k + 1 + a.length = k + (a.length + 1) by omega]

/-- The operations `ops` take the chip `st` to `st'` with the outputs `os`, whatever is on the pads. -/
def Blind (ops : List (Option HostOp)) (st : ChipState) (os : List ChipOut) (st' : ChipState) : Prop :=
  os.length = ops.length ∧ ∀ (k : Nat) (x : BitVec 20 × BitVec 20 × Env), runL ops k (withSync x.1 x.2.1 st) x.2.2 =
    (os, withSync (beside os k x).1 (beside os k x).2.1 st', (beside os k x).2.2)

/-- Two lists of operations in a row do what the first one does, and then what the second one does
from where the first has ended. -/
theorem runL_append : ∀ (a b : List (Option HostOp)) (k : Nat) (st : ChipState) (env : Env),
    runL (a ++ b) k st env = ((runL a k st env).1 ++ (runL b (k + a.length) (runL a k st env).2.1 (runL a k st env).2.2).1,
      (runL b (k + a.length) (runL a k st env).2.1 (runL a k st env).2.2).2)
  | [], _, _, _, _ => rfl
  | op :: a, b, k, st, env => by
      simp only [List.cons_append, runL, runL_append a b (k + 1), List.length_cons, show k + 1 + a.length = k + (a.length + 1) by omega]

namespace Blind
variable {a b : List (Option HostOp)} {st st' st'' : ChipState} {os os' : List ChipOut}

/-- Without an operation nothing happens. -/
theorem nil (st : ChipState) : Blind [] st [] st := ⟨rfl, fun _ _ => rfl⟩

/-- If two lists of operations are `Blind`, the second from where the first has ended, the two in a
row are `Blind` as well. -/
theorem append (h : Blind a st os st') (h' : Blind b st' os' st'') : Blind (a ++ b) st (os ++ os') st'' := by
  refine ⟨by simp [h.1, h'.1], fun k x => ?_⟩
  rw [runL_append, h.2 k x, h'.2 _ (beside os k x), beside_append, h.1]

/-- One clock is `Blind` if the chip does the same in it whatever is on the pads. -/
theorem one {op : Option HostOp} (h : ∀ s1 s2 p, ((withSync s1 s2 st).step p op).1 = withSync p s1 st') :
    Blind [op] st [st.outputs] st' :=
  ⟨rfl, fun k x => by simp only [runL, beside, h]; rfl⟩

/-- If one clock changes nothing, any number of them doesn't either. -/
theorem replicate (h : Blind [none] st [st.outputs] st) : ∀ n : Nat,
    Blind (List.replicate n none) st (List.replicate n st.outputs) st
  | 0 => nil st
  | n + 1 => by rw [List.replicate_succ, List.replicate_succ]; exact h.append (replicate h n)

end Blind

/-! ## Clocks in which no machine reads the pins -/

/-- Machine `i` executes nothing in this clock, or an instruction that doesn't read the pins. -/
def isBlind (st : ChipState) (i : Nat) : Bool :=
  !((st.sm i).hostExec || (st.enabled.getLsbD i && decide ((st.sm i).divCount = 0))) ||
    (st.sm i).pinsBlind { pinsIn := 0, imem := st.imemFn }

/-- One clock of a chip in which no machine reads the pins, apart from what is in the synchronizer. -/
def blindClock (st : ChipState) : Option ChipState :=
  (List.range numSM).foldlM (fun st i => if isBlind st i then some (st.stepSM 0 i) else none) st

/-- What a machine does that doesn't read the pins in this clock is the same for any levels on them. -/
theorem stepSM_view {st : ChipState} {i : Nat} (h : isBlind st i = true) (v : Word) (s1 s2 : BitVec 20) :
    (withSync s1 s2 st).stepSM v i = withSync s1 s2 (st.stepSM 0 i) := by
  have e : (withSync s1 s2 st).stepSM v i = withSync s1 s2 (st.stepSM v i) := rfl
  rw [e]
  congr 1
  simp only [isBlind, Bool.or_eq_true, Bool.not_eq_true'] at h
  simp only [ChipState.stepSM]
  rcases h with h | h
  · simp only [h, Bool.false_eq_true, ite_false]
  · rw [show SM.tick (st.cfg i) i { pinsIn := v, imem := st.imemFn } st.shared (st.sm i) =
      SM.tick (st.cfg i) i { pinsIn := 0, imem := st.imemFn } st.shared (st.sm i) from
        tick_pins (st.cfg i) i { pinsIn := 0, imem := st.imemFn } st.shared (st.sm i) v h]

/-- If no machine reads the pins in a clock, the clock is the same for whatever is on the pads. -/
theorem blindClock_blind {st st' : ChipState} (h : blindClock st = some st') : Blind [none] st [st.outputs] st' := by
  have key : ∀ (v : Word) (s1 s2 : BitVec 20) (l : List Nat) (st st' : ChipState),
      l.foldlM (fun st i => if isBlind st i then some (st.stepSM 0 i) else none) st = some st' →
        l.foldl (fun st i => st.stepSM v i) (withSync s1 s2 st) = withSync s1 s2 st' := by
    intro v s1 s2 l
    induction l with
    | nil => intro st st' h; simp only [List.foldlM_nil, pure, Option.some.injEq] at h; rw [h]; rfl
    | cons i l ih =>
        intro st st' h
        rw [List.foldlM_cons] at h
        by_cases hi : isBlind st i = true
        · rw [ite_eq_left hi] at h
          rw [List.foldl_cons, stepSM_view hi]
          exact ih _ _ h
        · rw [ite_eq_right hi] at h
          exact absurd h (by simp)
  refine Blind.one fun s1 s2 p => ?_
  simp only [ChipState.step, key _ s1 s2 _ st st' h]
  rfl

/-! ## A chip whose machines are off -/

/-- No machine is on and none has an instruction from the host to execute. -/
def atRest (st : ChipState) : Bool :=
  decide (st.sms.size = numSM) && st.enabled == 0 && (List.range numSM).all fun i => !(st.sm i).hostExec

/-- What `atRest` says, as a statement instead of a truth value. -/
theorem atRest_iff {st : ChipState} : atRest st = true ↔ st.sms.size = numSM ∧ st.enabled = 0 ∧ ∀ i, i < 3 → (st.sm i).hostExec = false := by
  simp only [atRest, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.not_eq_true', and_assoc]
  exact ⟨fun h => ⟨of_decide_eq_true h.1, h.2⟩, fun h => ⟨decide_eq_true h.1, h.2⟩⟩

/-- In a chip at rest the machines do nothing. -/
theorem steps_rest {st : ChipState} (h : atRest st = true) (v : Word) (s1 s2 : BitVec 20) :
    (List.range numSM).foldl (fun st i => st.stepSM v i) (withSync s1 s2 st) = withSync s1 s2 st := by
  obtain ⟨h1, h2, h3⟩ := atRest_iff.mp h
  have one : ∀ i, i < 3 → (withSync s1 s2 st).stepSM v i = withSync s1 s2 st := fun i hi => by
    have e : (withSync s1 s2 st).stepSM v i = withSync s1 s2 (st.stepSM v i) := rfl
    rw [e]
    congr 1
    exact Lanes.stepSM_off st v i (by rw [h1]; exact hi) (by simp [h2, h3 i hi])
  rw [show List.range numSM = [0, 1, 2] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, one 0 (by decide), one 1 (by decide), one 2 (by decide)]

/-- For a chip at rest, a clock without a host operation changes nothing but the synchronizer. -/
theorem atRest_blind {st : ChipState} (h : atRest st = true) : Blind [none] st [st.outputs] st :=
  Blind.one fun s1 s2 p => by simp only [ChipState.step, steps_rest h]; rfl

/-- A host write doesn't look at the synchronizer. -/
theorem hostWrite_sync (st : ChipState) (a : BitVec 7) (v : Word) (s1 s2 : BitVec 20) :
    (withSync s1 s2 st).hostWrite a v = withSync s1 s2 (st.hostWrite a v) := by
  unfold ChipState.hostWrite
  by_cases h1 : a = Reg.ctrl
  · rw [ite_eq_left h1, ite_eq_left h1]; rfl
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : a = Reg.fdebug
  · rw [ite_eq_left h2, ite_eq_left h2]; rfl
  rw [ite_eq_right h2, ite_eq_right h2]
  by_cases h3 : a = Reg.irq
  · rw [ite_eq_left h3, ite_eq_left h3]; rfl
  rw [ite_eq_right h3, ite_eq_right h3]
  by_cases h4 : a = Reg.irqForce
  · rw [ite_eq_left h4, ite_eq_left h4]; rfl
  rw [ite_eq_right h4, ite_eq_right h4]
  by_cases h5 : a = Reg.gpioOeInv
  · rw [ite_eq_left h5, ite_eq_left h5]; rfl
  rw [ite_eq_right h5, ite_eq_right h5]
  by_cases h6 : a = Reg.gpioOutInv
  · rw [ite_eq_left h6, ite_eq_left h6]; rfl
  rw [ite_eq_right h6, ite_eq_right h6]
  by_cases h7 : a = Reg.gpioInInv
  · rw [ite_eq_left h7, ite_eq_left h7]; rfl
  rw [ite_eq_right h7, ite_eq_right h7]
  by_cases h8 : a.toNat ≥ 0x10 ∧ a.toNat < 0x14
  · rw [ite_eq_left h8, ite_eq_left h8]
    dsimp only
    by_cases h9 : (st.sm (a.toNat - 0x10)).tx.isFull = true
    · rw [ite_eq_left h9, ite_eq_left (show ((withSync s1 s2 st).sm (a.toNat - 0x10)).tx.isFull = true from h9)]; rfl
    · rw [ite_eq_right h9, ite_eq_right (show ¬ ((withSync s1 s2 st).sm (a.toNat - 0x10)).tx.isFull = true from h9)]; rfl
  rw [ite_eq_right h8, ite_eq_right h8]
  by_cases h9 : a.toNat ≥ 0x40 ∧ a.toNat < 0x60
  · rw [ite_eq_left h9, ite_eq_left h9]; rfl
  rw [ite_eq_right h9, ite_eq_right h9]
  split <;> rfl

/-- A host write to a chip at rest does the same whatever is on the pads. -/
theorem write_blind {st : ChipState} (h : atRest st = true) (a : BitVec 7) (v : Word) :
    Blind [some (.write a v)] st [st.outputs] (st.hostWrite a v) :=
  Blind.one fun s1 s2 p => by simp only [ChipState.step, steps_rest h, hostWrite_sync]; rfl

/-! ## The boot -/

/-- The writes `ws` to a chip whose machines are off, one after the other: the outputs, as runs of
equal clocks, and the chip at the end, apart from its synchronizer. The result is `none` if a
machine is on, or if an instruction reads the pins or takes more than a clock. -/
def chipBoot : List (BitVec 7 × Word) → ChipState → Option (List (Nat × ChipOut) × ChipState)
  | [], st => some ([], st)
  | w :: ws, st =>
      if atRest st then
        match blindClock (st.hostWrite w.1 w.2) with
        | some st1 =>
            if atRest st1 then
              (chipBoot ws st1).map fun r =>
                ((323, st.outputs) :: (1, (st.hostWrite w.1 w.2).outputs) :: (2, st1.outputs) :: r.1, r.2)
            else none
        | none => none
      else none

/-- **What `chipBoot` works out is what happens**, whatever is on the pads. -/
theorem chipBoot_blind : ∀ {ws : List (BitVec 7 × Word)} {st st' : ChipState} {r : List (Nat × ChipOut)},
    chipBoot ws st = some (r, st') → Blind (sessionOps ws) st (Lanes.expand r) st'
  | [], st, st', r, h => by
      simp only [chipBoot, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Blind.nil _
  | w :: ws, st, st', r, h => by
      rw [chipBoot] at h
      split at h
      · rename_i h0
        split at h
        · rename_i st1 h1
          split at h
          · rename_i h2
            obtain ⟨⟨r', st2⟩, h3, h4⟩ := Option.map_eq_some_iff.mp h
            simp only [Prod.mk.injEq] at h4
            obtain ⟨rfl, rfl⟩ := h4
            have hb := (((((atRest_blind h0).replicate 322).append (write_blind h0 w.1 w.2)).append (blindClock_blind h1)).append
              ((atRest_blind h2).replicate 2)).append (chipBoot_blind h3)
            have e : sessionOps (w :: ws) = (List.replicate 322 none ++ [some (.write w.1 w.2)] ++ [none]) ++ List.replicate 2 none ++
                sessionOps ws := by
              simp only [sessionOps, List.flatMap_cons, List.append_assoc]; rfl
            have e' : Lanes.expand ((323, st.outputs) :: (1, (st.hostWrite w.1 w.2).outputs) :: (2, st1.outputs) :: r') =
                (List.replicate 322 st.outputs ++ [st.outputs] ++ [(st.hostWrite w.1 w.2).outputs]) ++ List.replicate 2 st1.outputs ++
                  Lanes.expand r' := by
              simp only [Lanes.expand_cons, List.append_assoc]
              rw [show (323 : Nat) = 322 + 1 from rfl, ← List.replicate_append_replicate (n := 322) (m := 1), List.append_assoc]
              rfl
            rw [e, e']
            exact hb
          · simp at h
        · simp at h
      · simp at h

/-- A word in a TX FIFO changes neither the outputs nor that the machines are off. -/
theorem push_rest {st : ChipState} (h : atRest st = true) (sm : Fin 3) (v : Word) :
    atRest (push st sm v) = true ∧ (push st sm v).outputs = st.outputs := by
  obtain ⟨h1, h2, h3⟩ := atRest_iff.mp h
  have key : ∀ s : SMState, s.hostExec = (st.sm sm).hostExec → atRest (st.setSM sm s) = true := fun s hs => by
    refine atRest_iff.mpr ⟨by simp [ChipState.setSM, h1], h2, fun i hi => ?_⟩
    by_cases hi' : (sm : Nat) = i
    · subst hi'
      simp only [ChipState.sm, ChipState.setSM, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, h1]
      simp [numSM, hs, h3 sm sm.isLt]
    · have := h3 i hi
      simp only [ChipState.sm, ChipState.setSM, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, hi', ite_false] at this ⊢
      exact this
  rw [Lanes.push_eq]
  split
  · exact ⟨key _ rfl, rfl⟩
  · exact ⟨key _ rfl, rfl⟩

/-- When the host sends words for a TX FIFO over SPI, the outputs stay as they are and the machines
stay off, whatever is on the pads. -/
theorem pushes_blind (sm : Fin 3) : ∀ (words : List Word) {st : ChipState}, atRest st = true →
    atRest (words.foldl (fun st w => push st sm w) st) = true ∧ (words.foldl (fun st w => push st sm w) st).outputs = st.outputs ∧
      Blind (sessionOps (txW sm words)) st (List.replicate (326 * words.length) st.outputs) (words.foldl (fun st w => push st sm w) st)
  | [], st, h => ⟨h, rfl, Blind.nil st⟩
  | w :: ws, st, h => by
      obtain ⟨h1, h2⟩ := push_rest h sm w
      obtain ⟨a1, a2, a3⟩ := pushes_blind sm ws h1
      refine ⟨a1, a2.trans h2, ?_⟩
      have hb := ((((atRest_blind h).replicate 322).append (write_blind h (Reg.txf sm) w)).append ((atRest_blind h1).replicate 3)).append a3
      rw [h2] at hb
      have e : List.replicate (326 * (w :: ws).length) st.outputs = List.replicate 322 st.outputs ++ [st.outputs] ++
          List.replicate 3 st.outputs ++ List.replicate (326 * ws.length) st.outputs := by
        rw [show [st.outputs] = List.replicate 1 st.outputs from rfl, List.replicate_append_replicate, List.replicate_append_replicate,
          List.replicate_append_replicate, List.length_cons]
        congr 1; omega
      rw [e]
      have e' : sessionOps (txW sm (w :: ws)) = List.replicate 322 none ++ [some (.write (Reg.txf sm) w)] ++
          List.replicate 3 none ++ sessionOps (txW sm ws) := by
        simp only [sessionOps, txW, List.map_cons, List.flatMap_cons]; rfl
      rw [e']
      exact hb

/-- The write that switches machines on takes effect in clock 322 of its frame, counted from 0. -/
theorem enable_blind {st : ChipState} (h : atRest st = true) (mask : Nat) :
    Blind (List.replicate 322 none ++ [some (.write Reg.ctrl (BitVec.ofNat 32 mask))]) st (List.replicate 323 st.outputs) (enable st mask) := by
  have := ((atRest_blind h).replicate 322).append (write_blind h Reg.ctrl (BitVec.ofNat 32 mask))
  rwa [show [st.outputs] = List.replicate 1 st.outputs from rfl, List.replicate_append_replicate] at this

/-- The outputs of a boot: those of the load, `r`, and then `o` while `m` words are queued and until
the machine is on. -/
def bootOuts (r : List (Nat × ChipOut)) (m : Nat) (o : ChipOut) : List ChipOut := Lanes.expand r ++ List.replicate (326 * m + 323) o

/-- Loading, queueing words and switching on, up to the clock in which the machines are on. -/
theorem boot_blind {sm : Fin 3} {ws : List (BitVec 7 × Word)} {r : List (Nat × ChipOut)} {st0 st : ChipState}
    (hb : chipBoot ws st0 = some (r, st)) (hr : atRest st = true) (words : List Word) (mask : Nat) :
    Blind (sessionOps (ws ++ txW sm words) ++ (List.replicate 322 none ++ [some (.write Reg.ctrl (BitVec.ofNat 32 mask))])) st0
      (bootOuts r words.length st.outputs) (enable (words.foldl (fun st w => push st sm w) st) mask) := by
  obtain ⟨h1, h2, h3⟩ := pushes_blind sm words hr
  have h := ((chipBoot_blind hb).append h3).append (enable_blind h1 mask)
  rw [h2, List.append_assoc (Lanes.expand r), List.replicate_append_replicate] at h
  rwa [show sessionOps (ws ++ txW sm words) = sessionOps ws ++ sessionOps (txW sm words) from List.flatMap_append]

/-! ## Runs of the model, moved in time -/

/-- The environment as it is from clock `k` on: a stimulus has its schedule moved `k` clocks back. -/
def later (k : Nat) : Env → Env
  | .stimulus s => .stimulus (s.map fun x => (x.1 - k, x.2))
  | env => env

/-- In clock `c`, `later k env` has the pads that `env` has in clock `k + c`. -/
theorem pads_later (k : Nat) (env : Env) (c : Nat) (o : ChipOut) :
    (later k env).pads c o = ((env.pads (k + c) o).1, later k (env.pads (k + c) o).2) := by
  cases env with
  | stimulus s =>
      have h : (s.map fun x => (x.1 - k, x.2)).filter (fun (c', _) => c' ≤ c) =
          (s.filter fun (c', _) => c' ≤ k + c).map fun x => (x.1 - k, x.2) := by
        rw [List.filter_map]
        congr 1
        apply List.filter_congr
        intro x _
        simp only [Function.comp, decide_eq_decide]
        omega
      simp only [later, Env.pads, h, List.foldl_map]
  | _ => rfl

/-- A run that starts at clock `k` is a run from clock 0 with the environment moved. -/
theorem runL_later (k : Nat) : ∀ (ops : List (Option HostOp)) (c : Nat) (st : ChipState) (env : Env),
    runL ops c st (later k env) =
      ((runL ops (k + c) st env).1, (runL ops (k + c) st env).2.1, later k (runL ops (k + c) st env).2.2)
  | [], _, _, _ => rfl
  | op :: ops, c, st, env => by
      simp only [runL, pads_later, runL_later k ops (c + 1)]
      rfl

/-- The writes `ws` in frames that begin at clock `k`, each with the clock in which it takes effect. -/
def writesAt : Nat → List (BitVec 7 × Word) → List (Nat × HostOp)
  | _, [] => []
  | k, w :: ws => (k + 322, .write w.1 w.2) :: writesAt (k + 326) ws

/-- No write takes effect before clock 322 of the first frame. -/
theorem writesAt_early : ∀ (ws : List (BitVec 7 × Word)) (k c : Nat), c < k + 322 → (writesAt k ws).find? (·.1 = c) = none
  | [], _, _, _ => rfl
  | w :: ws, k, c, hc => by
      rw [writesAt, List.find?_cons_of_neg (by simp; omega)]
      exact writesAt_early ws (k + 326) c (by omega)

/-- `runOps` of the protocol proofs is `runL` with the operations at their clocks. -/
theorem runOps_runL (ops : List (Nat × HostOp)) : ∀ (n k : Nat) (st : ChipState) (env : Env) (outs : Array ChipOut),
    runOpsAux n k ops st env outs =
      (outs.toList ++ (runL ((List.range' k n).map fun c => (ops.find? (·.1 = c)).map (·.2)) k st env).1,
        (runL ((List.range' k n).map fun c => (ops.find? (·.1 = c)).map (·.2)) k st env).2)
  | 0, _, _, _, _ => by simp [runOpsAux, runL]
  | n + 1, k, _, _, _ => by
      unfold runOpsAux
      dsimp only
      rw [runOps_runL ops n (k + 1), List.range'_succ, List.map_cons]
      simp [runL]

/-- The writes `ws`, at the clocks that `writesAt` gives them, are what the SPI port asks for during
their frames. -/
theorem writesAt_ops (n : Nat) : ∀ (ws : List (BitVec 7 × Word)) (k : Nat),
    ((List.range' k (326 * ws.length + n)).map fun c => ((writesAt k ws).find? (·.1 = c)).map (·.2)) =
      sessionOps ws ++ List.replicate n none
  | [], k => by
      simp only [writesAt, List.find?_nil, Option.map_none, List.length_nil, Nat.mul_zero, Nat.zero_add]
      rw [List.map_const', List.length_range']
      rfl
  | w :: ws, k => by
      have other : ∀ c, c ≠ k + 322 → ((writesAt k (w :: ws)).find? (·.1 = c)).map (·.2) =
          ((writesAt (k + 326) ws).find? (·.1 = c)).map (·.2) := fun c hc => by
        rw [writesAt, List.find?_cons_of_neg (by simp; omega)]
      have quiet : ∀ (i m : Nat), (∀ c, i ≤ c → c < i + m → c ≠ k + 322 ∧ c < k + 326 + 322) →
          (List.range' i m).map (fun c => ((writesAt k (w :: ws)).find? (·.1 = c)).map (·.2)) = List.replicate m none := fun i m h => by
        rw [List.eq_replicate_iff]
        refine ⟨by simp, fun x hx => ?_⟩
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
        rw [List.mem_range'_1] at hc
        rw [other c (h c hc.1 hc.2).1, writesAt_early ws (k + 326) c (h c hc.1 hc.2).2]; rfl
      rw [show 326 * (w :: ws).length + n = 322 + (1 + (3 + (326 * ws.length + n))) by simp; omega,
        ← List.range'_append_1, ← List.range'_append_1, ← List.range'_append_1, List.map_append, List.map_append, List.map_append]
      have h2 : (List.range' (k + 322) 1).map (fun c => ((writesAt k (w :: ws)).find? (·.1 = c)).map (·.2)) =
          [some (.write w.1 w.2)] := by
        simp [List.range'_succ, writesAt]
      have h4 : (List.range' (k + 322 + 1 + 3) (326 * ws.length + n)).map (fun c => ((writesAt k (w :: ws)).find? (·.1 = c)).map (·.2)) =
          sessionOps ws ++ List.replicate n none := by
        rw [← writesAt_ops n ws (k + 326)]
        apply List.map_congr_left
        intro c hc
        rw [List.mem_range'_1] at hc
        exact other c (by omega)
      rw [quiet k 322 (fun c _ _ => by omega), h2, quiet (k + 322 + 1) 3 (fun c _ _ => by omega), h4]
      simp only [sessionOps, List.flatMap_cons, List.append_assoc]
      rfl

/-- What follows the write that switches the machines on is `runOps` of the model. -/
theorem runL_after (after : List (BitVec 7 × Word)) (n : Nat) (st : ChipState) (env : Env) :
    runL (List.replicate 3 none ++ (sessionOps after ++ List.replicate n none)) 0 st env =
      runOps st env (3 + (326 * after.length + n)) (writesAt 3 after) := by
  have e : (List.range' 0 (3 + (326 * after.length + n))).map (fun c => ((writesAt 3 after).find? (·.1 = c)).map (·.2)) =
      List.replicate 3 none ++ (sessionOps after ++ List.replicate n none) := by
    rw [← List.range'_append_1, List.map_append, Nat.zero_add, writesAt_ops n after 3]
    congr 1
    rw [List.eq_replicate_iff]
    refine ⟨by simp, fun x hx => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range'_1] at hc
    rw [writesAt_early after 3 c (by omega)]; rfl
  rw [runOps, runOps_runL, e]
  simp

/-! ## The environment during the boot -/

/-- A run has one output for each clock. -/
theorem length_runL : ∀ (ops : List (Option HostOp)) (k : Nat) (st : ChipState) (env : Env), (runL ops k st env).1.length = ops.length
  | [], _, _, _ => rfl
  | _ :: ops, k, _, _ => congrArg (· + 1) (length_runL ops (k + 1) _ _)

/-- What an environment does beside a boot whose outputs are `a` and then `o` at least twice. It
stays in the set `S` beside `a`, and beside `o` it has the pads `p` and goes to `env'`. -/
theorem beside_settles {S : Env → Prop} {a : List ChipOut} {m : Nat} {o : ChipOut} {p : BitVec 20} {env env' : Env} (h0 : S env)
    (h1 : S env') (h : ∀ c e, S e → ∀ o' ∈ a, S (e.pads c o').2)
    (ho : ∀ c, c < a.length + (m + 2) → ∀ e, S e → e.pads c o = (p, env')) (x : BitVec 20 × BitVec 20) :
    beside (a ++ List.replicate (m + 2) o) 0 (x.1, x.2, env) = (p, p, env') := by
  have key : ∀ (os : List ChipOut) (k : Nat) (x : BitVec 20 × BitVec 20 × Env), (∀ o' ∈ os, o' ∈ a) → S x.2.2 → S (beside os k x).2.2 := by
    intro os
    induction os with
    | nil => intro k x _ hx; exact hx
    | cons o' os ih =>
        intro k x hm hx
        exact ih _ _ (fun o hq => hm o (List.mem_cons_of_mem _ hq)) (h k _ hx o' (hm o' List.mem_cons_self))
  have last : ∀ (j k : Nat) (x : BitVec 20 × BitVec 20 × Env), k + (j + 2) = a.length + (m + 2) → S x.2.2 →
      beside (List.replicate (j + 2) o) k x = (p, p, env') := by
    intro j
    induction j with
    | zero =>
        intro k x hk hx
        simp only [List.replicate_succ, List.replicate_zero, beside, ho k (by omega) _ hx, ho (k + 1) (by omega) _ h1]
    | succ j ih =>
        intro k x hk hx
        rw [List.replicate_succ, beside]
        exact ih (k + 1) _ (by omega) (by rw [ho k (by omega) _ hx]; exact h1)
  rw [beside_append]
  exact last m (0 + a.length) _ (by omega) (key a 0 (x.1, x.2, env) (fun _ h => h) h0)

/-- A stimulus that holds every pad high before clock `K`. -/
def highUntil (K : Nat) (s : List (Nat × BitVec 20)) : Bool := s.all fun x => decide (K ≤ x.1) || x.2 == BitVec.allOnes 20

/-- Before clock `K`, the pads of a stimulus that is `highUntil K` are those of an idle bus. -/
theorem pads_high {K : Nat} {s : List (Nat × BitVec 20)} (h : highUntil K s = true) {c : Nat} (hc : c < K) (o : ChipOut) :
    ((Env.stimulus s).pads c o).1 = UartTx.idlePads o := by
  have key : ∀ (s : List (Nat × BitVec 20)) (v : BitVec 20), v = BitVec.allOnes 20 → highUntil K s = true →
      (s.filter fun (c', _) => c' ≤ c).foldl (fun _ (_, v) => v) v = BitVec.allOnes 20 := by
    intro s
    induction s with
    | nil => intro v hv _; exact hv
    | cons x s ih =>
        intro v hv h
        simp only [highUntil, List.all_cons, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        rw [List.filter_cons]
        by_cases hx : x.1 ≤ c
        · simp only [hx, decide_true, ite_true, List.foldl_cons]
          exact ih _ (by rcases h.1 with h | h; omega; exact h) h.2
        · simp only [hx, decide_false, Bool.false_eq_true, ite_false]
          exact ih v hv h.2
  simp only [UartTx.idlePads, UartTx.idleEnv, constEnv, Env.pads, key s _ rfl h]
  rfl

/-- Beside a boot, a stimulus that is high until the machine is on leaves the pads of an idle bus. -/
theorem beside_high {s : List (Nat × BitVec 20)} {r : List (Nat × ChipOut)} {m : Nat} {o : ChipOut}
    (h : highUntil (bootOuts r m o).length s = true) :
    beside (bootOuts r m o) 0 (0, 0, .stimulus s) = (UartTx.idlePads o, UartTx.idlePads o, .stimulus s) :=
  beside_settles (S := (· = .stimulus s)) (m := 326 * m + 321) rfl rfl (fun _ _ he _ _ => by rw [he]; rfl)
    (fun c hc _ he => by
      rw [he]
      exact Prod.ext (pads_high h (by simp only [bootOuts, List.length_append, List.length_replicate]; omega) o) rfl) (0, 0)

/-- A loopback has the same pads whenever the outputs are the same. -/
theorem beside_loopback {env : Env} (h : ∀ c o, env.pads c o = ((env.pads 0 o).1, env)) (r : List (Nat × ChipOut)) (m : Nat) (o : ChipOut) :
    beside (bootOuts r m o) 0 (0, 0, env) = ((env.pads 0 o).1, (env.pads 0 o).1, env) :=
  beside_settles (S := (· = env)) (m := 326 * m + 321) rfl rfl (fun _ _ he _ _ => by rw [he, h]) (fun c _ _ he => by rw [he, h]) (0, 0)

/-- A device whose pads don't depend on the clock and that stays in the set `S` beside the outputs
of the boot. The last of these outputs takes it back to `env`, where it was before the boot. -/
theorem beside_peer {S : Env → Prop} {env : Env} (h0 : S env) {r : List (Nat × ChipOut)} {m : Nat} {o : ChipOut} {p : BitVec 20}
    (h : ∀ c e, S e → ∀ x ∈ r, S (e.pads c x.2).2) (ho : ∀ c e, S e → e.pads c o = (p, env)) :
    beside (bootOuts r m o) 0 (0, 0, env) = (p, p, env) :=
  beside_settles (m := 326 * m + 321) h0 h0 (fun c e he o' ho' => by
    obtain ⟨x, hx, hx'⟩ := List.mem_flatMap.mp ho'
    rw [(List.mem_replicate.mp hx').2]
    exact h c e he x hx) (fun c _ e he => ho c e he) (0, 0)

/-! ## The theorem -/

/-- The chip `st` with `words` in the TX FIFO of machine `sm` and the machines of `mask` on. -/
def ready (st : ChipState) (sm : Nat) (words : List Word) (mask : Nat) : ChipState :=
  enable (words.foldl (fun st w => push st sm w) st) mask

/-- Queueing words and switching machines on (`ready`) has nothing to do with the levels in the
input synchronizer. -/
theorem ready_sync (s1 s2 : BitVec 20) (st : ChipState) (sm : Nat) (words : List Word) (mask : Nat) :
    ready (withSync s1 s2 st) sm words mask = withSync s1 s2 (ready st sm words mask) := by
  have key : ∀ (ws : List Word) (st : ChipState), ws.foldl (fun st w => push st sm w) (withSync s1 s2 st) =
      withSync s1 s2 (ws.foldl (fun st w => push st sm w) st) := by
    intro ws
    induction ws with
    | nil => intro st; rfl
    | cons w ws ih => intro st; rw [List.foldl_cons, List.foldl_cons, push, hostWrite_sync]; exact ih _
  rw [ready, key, enable, hostWrite_sync]; rfl

/-- Queueing words and switching machines on can change places, so `ready` is also the state that
the runs in `Corollary.Proofs` start from. -/
theorem ready_eq (sm : Fin 3) (mask : Fin 16) : ∀ (words : List Word) {st : ChipState}, st.sms.size = numSM →
    ready st sm words mask = words.foldl (fun st w => push st sm w) (enable st mask)
  | [], _, _ => rfl
  | w :: ws, st, h => by
      have h2 : (push st sm w).sms.size = numSM := by rw [Lanes.push_eq]; split <;> simp [ChipState.setSM, h]
      exact (ready_eq sm mask ws h2).trans (by rw [Lanes.enable_push h sm w mask, List.foldl_cons])

/-- **A session of the model.** After a reset the host sends the writes `ws` over SPI while every
machine is off, queues `words` for machine `sm`, switches the machines of `mask` on, sends the
writes `after` to any registers, and leaves the port alone for `n` clocks, in a loop with `env`. The
outputs are those of the boot and then those of the rest of the session, from the chip that is
`ready`. The chip and the environment at the end are those of that rest.

`hb` works out `ws`, which lead to the chip `st`. `he` says what the environment does beside the
outputs of the boot: the pads of its last two clocks, which are in the synchronizer when the
machines start, and the environment after it. -/
theorem onModel_run {ws : List (BitVec 7 × Word)} {r : List (Nat × ChipOut)} {st : ChipState}
    (hb : chipBoot ws {} = some (r, withSync 0 0 st)) (hr : atRest st = true) (sm : Fin 3) (words : List Word) (mask : Nat)
    (after : List (BitVec 7 × Word)) (n : Nat) {env env' : Env} {p q : BitVec 20}
    (he : beside (bootOuts r words.length st.outputs) 0 (0, 0, env) = (p, q, env')) :
    let run := runL (List.replicate 3 none ++ (sessionOps after ++ List.replicate n none)) (bootOuts r words.length st.outputs).length
      (withSync p q (ready st sm words mask)) env'
    onModel (sessionW ws sm words mask after) n env = (bootOuts r words.length st.outputs ++ run.1, run.2) := by
  intro run
  obtain ⟨hl, hB⟩ := boot_blind hb (show atRest (withSync 0 0 st) = true from hr) words mask
  have hB := hB 0 (0, 0, env)
  have hops : sessionOps (sessionW ws sm words mask after) ++ List.replicate n none =
      (sessionOps (ws ++ txW sm words) ++ (List.replicate 322 none ++ [some (.write Reg.ctrl (BitVec.ofNat 32 mask))])) ++
        (List.replicate 3 none ++ (sessionOps after ++ List.replicate n none)) := by
    simp only [sessionW, sessionOps, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    rfl
  dsimp only at hB
  have e0 : (withSync 0 0 {} : ChipState) = {} := rfl
  have e1 : (withSync 0 0 st).outputs = st.outputs := rfl
  have e2 : enable (words.foldl (fun st w => push st sm w) (withSync 0 0 st)) mask = withSync 0 0 (ready st sm words mask) :=
    ready_sync 0 0 st sm words mask
  rw [e0, e1, he, e2] at hB
  unfold onModel
  rw [hops, runL_append, ← hl, e1, hB, Nat.zero_add]
  rfl

/-- **From the model to the RTL pins.** In the session of `onModel_run` the output pins
of the Verilog are those of the boot and after them those of `runOps` on the model, from the chip
that is `ready`. At the end the RX FIFOs, the interrupt flags and the environment are those of that
run. -/
theorem onPins_run {ws : List (BitVec 7 × Word)} {r : List (Nat × ChipOut)} {st : ChipState}
    (hb : chipBoot ws {} = some (r, withSync 0 0 st)) (hr : atRest st = true) (sm : Fin 3) (words : List Word) (mask : Nat)
    (after : List (BitVec 7 × Word)) (n : Nat) {env env' : Env} {p q : BitVec 20}
    (he : beside (bootOuts r words.length st.outputs) 0 (0, 0, env) = (p, q, env')) :
    let K := (bootOuts r words.length st.outputs).length
    let run := runOps (withSync p q (ready st sm words mask)) (later K env') (3 + (326 * after.length + n)) (writesAt 3 after)
    (onPins (sessionW ws sm words mask after) n env).1 = bootOuts r words.length st.outputs ++ run.1 ∧
      (∀ k, rxOfR (onPins (sessionW ws sm words mask after) n env).2.1.chip k = (run.2.1.sm k).rx.data) ∧
      (onPins (sessionW ws sm words mask after) n env).2.1.chip.top.ch_irq_0 = run.2.1.shared.irq ∧
      later K (onPins (sessionW ws sm words mask after) n env).2.2 = run.2.2 := by
  intro K run
  have hrun := onModel_run hb hr sm words mask after n he
  have hlat := runL_later K (List.replicate 3 none ++ (sessionOps after ++ List.replicate n none)) 0
    (withSync p q (ready st sm words mask)) env'
  rw [runL_after, Nat.add_zero] at hlat
  obtain ⟨h1, h2, h3, h4⟩ := onPins_eq (sessionW ws sm words mask after) n env
  rw [h1, h3, h4, hrun]
  refine ⟨?_, fun k => ?_, ?_, ?_⟩
  · exact congrArg (bootOuts r words.length st.outputs ++ ·) (congrArg (·.1) hlat).symm
  · rw [h2 k, hrun]; exact congrArg (fun x => (x.2.1.sm k).rx.data) hlat.symm
  · exact congrArg (fun x => x.2.1.shared.irq) hlat.symm
  · exact (congrArg (fun x => x.2.2) hlat).symm

/-! ## Runs without more writes

A theorem of `Corollary.Proofs` starts from `loaded`, which has every bit of the synchronizer high.
On the real pins the synchronizer also holds the levels of the pins that the chip drives. The
difference is gone after two clocks. So it's enough that no machine reads the pins for that long, or
that the two runs agree for that long. -/

/-- `runCollect` is a run without host operations. -/
theorem runCollect_runL (st : ChipState) (env : Env) (n : Nat) : runCollect st env n = runL (List.replicate n none) 0 st env := by
  have key : ∀ (n k : Nat) (st : ChipState) (env : Env) (outs : Array ChipOut), runCollectAux n k st env outs =
      (outs.toList ++ (runL (List.replicate n none) k st env).1, (runL (List.replicate n none) k st env).2) := by
    intro n
    induction n with
    | zero => intro k st env outs; simp [runCollectAux, runL]
    | succ n ih =>
        intro k st env outs
        unfold runCollectAux
        dsimp only
        rw [ih, List.replicate_succ]
        simp [runL]
  rw [runCollect, key]; simp

/-- Without writes after the machines are on, the rest is `runCollect`. -/
theorem runOps_nil (n : Nat) (st : ChipState) (env : Env) :
    runOps st env (3 + (326 * ([] : List (BitVec 7 × Word)).length + n)) (writesAt 3 []) = runCollect st env (3 + n) := by
  rw [← runL_after, runCollect_runL, ← List.replicate_append_replicate (n := 3)]; rfl

/-- `runCollect` gives one output for each clock. -/
theorem length_runCollect (st : ChipState) (env : Env) (n : Nat) : (runCollect st env n).1.length = n := by
  rw [runCollect_runL, length_runL, List.length_replicate]

/-- From the third clock on, a run from `st` in `env` doesn't depend on whether the synchronizer
starts with `s1` and `s2` or with what `st` has there, and the outputs of the first two clocks are
the same. -/
def Settles (s1 s2 : BitVec 20) (st : ChipState) (env : Env) : Prop :=
  ∀ n, runCollect (withSync s1 s2 st) env (2 + n) = runCollect st env (2 + n)

/-- No machine reads the pins in the next two clocks. -/
def blindTwice (st : ChipState) : Bool := ((blindClock st).bind blindClock).isSome

/-- If no machine reads the pins in the first two clocks, it doesn't matter what the synchronizer
holds at the start. -/
theorem settles_blind {st : ChipState} (h : blindTwice st = true) (s1 s2 : BitVec 20) (env : Env) : Settles s1 s2 st env := by
  intro n
  obtain ⟨st2, h⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  have hb := (blindClock_blind h1).append (blindClock_blind h2)
  have key : ∀ x : BitVec 20 × BitVec 20, runL [none, none] 0 (withSync x.1 x.2 st) env = runL [none, none] 0 st env := fun x => by
    have e := (hb.2 0 (x.1, x.2, env)).trans (hb.2 0 (st.sync1, st.sync2, env)).symm
    exact e
  rw [runCollect_runL, runCollect_runL, ← List.replicate_append_replicate, runL_append, runL_append,
    show List.replicate 2 none = [none, none] from rfl, key (s1, s2)]

/-- If the chip already has the levels of the last two clocks of the boot in its synchronizer,
nothing changes. -/
theorem settles_sync (p : BitVec 20) (st : ChipState) (sm : Nat) (words : List Word) (mask : Nat) (env : Env) :
    Settles p p (ready (withSync p p st) sm words mask) env := by
  intro n
  rw [ready_sync]
  rfl

/-- Two chips show the same outputs for two clocks beside idle pads and are equal after them. -/
def meets (st st' : ChipState) : Bool :=
  decide ((runCollect st UartTx.idleEnv 2).1 = (runCollect st' UartTx.idleEnv 2).1) &&
    decide ((runCollect st UartTx.idleEnv 2).2.1 = (runCollect st' UartTx.idleEnv 2).2.1)

/-- If the levels `s1` and `s2` in the synchronizer make no difference beside idle pads (`meets`),
they make none beside a stimulus that holds every pad high for two clocks. -/
theorem settles_stim {st : ChipState} {s1 s2 : BitVec 20} (h : meets (withSync s1 s2 st) st = true) {s : List (Nat × BitVec 20)}
    (hs : highUntil 2 s = true) : Settles s1 s2 st (.stimulus s) := by
  intro n
  simp only [meets, Bool.and_eq_true, decide_eq_true_eq, runCollect_runL] at h
  have two : ∀ st : ChipState, runL (List.replicate 2 none) 0 st (.stimulus s) =
      ((runL (List.replicate 2 none) 0 st UartTx.idleEnv).1, (runL (List.replicate 2 none) 0 st UartTx.idleEnv).2.1, .stimulus s) := by
    intro st
    have hp : ∀ c, c < 2 → ∀ o, (Env.stimulus s).pads c o = (UartTx.idlePads o, .stimulus s) := fun c hc o =>
      Prod.ext (pads_high hs hc o) rfl
    simp only [show List.replicate 2 none = [none, (none : Option HostOp)] from rfl, runL, hp 0 (by decide), hp (0 + 1) (by decide),
      UartTx.idleEnv_pads]
  rw [runCollect_runL, runCollect_runL, ← List.replicate_append_replicate, runL_append, runL_append, two, two, h.1, h.2]

/-- The outputs while the writes `ws` are sent to a chip after a reset, as runs of equal clocks. -/
def bootRuns (ws : List (BitVec 7 × Word)) : List (Nat × ChipOut) := ((chipBoot ws {}).map (·.1)).getD []

/-- After a reset the writes `ws` leave the chip `st`, apart from its synchronizer, with every
machine off. -/
structure Boots (ws : List (BitVec 7 × Word)) (st : ChipState) : Prop where
  boot : (chipBoot ws {}).map (·.2) = some (withSync 0 0 st)
  rest : atRest st = true

/-- If the writes `ws` leave the chip `st`, `chipBoot` gives the outputs `bootRuns ws`, and `st`
with zeros in its synchronizer. -/
theorem Boots.eq {ws : List (BitVec 7 × Word)} {st : ChipState} (h : Boots ws st) :
    chipBoot ws {} = some (bootRuns ws, withSync 0 0 st) := by
  obtain ⟨⟨r, s⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h.boot
  rw [bootRuns, h1, ← h2]; rfl

/-- The clock in which the machines are on, after the writes `ws` and `m` queued words. -/
def onClock (ws : List (BitVec 7 × Word)) (m : Nat) : Nat := 326 * (ws.length + m) + 323

/-- The outputs before the machines are on, which is in clock `onClock ws m`. `o` is the last of
them. -/
def outsBefore (ws : List (BitVec 7 × Word)) (m : Nat) (o : ChipOut) : List ChipOut := bootOuts (bootRuns ws) m o

/-- What a function of the outputs shows before the machines are on, from its runs of equal values. -/
theorem outsBefore_map {β : Type} [DecidableEq β] (f : ChipOut → β) {ws : List (BitVec 7 × Word)} {m : Nat} {o : ChipOut}
    {l : List (Nat × β)} (h : Lanes.squash (Lanes.mapRuns f (bootRuns ws ++ [(326 * m + 323, o)])) = Lanes.squash l) :
    (outsBefore ws m o).map f = Lanes.expand l := by
  rw [← Lanes.expand_congr h, ← Lanes.map_expand, Lanes.expand_append]
  simp [outsBefore, bootOuts]

/-- Each write takes 326 clocks. -/
theorem length_session (ws : List (BitVec 7 × Word)) : (sessionOps ws).length = 326 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      rw [show sessionOps (w :: ws) = (List.replicate 322 none ++ [some (.write w.1 w.2)] ++ [none, none, none]) ++ sessionOps ws from
        List.flatMap_cons]
      simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil, ih]; omega

/-- If the writes `ws` lead to `st`, they also lead to `st` with anything else in its synchronizer. -/
theorem Boots.sync {ws : List (BitVec 7 × Word)} {st : ChipState} (h : Boots ws st) (s1 s2 : BitVec 20) : Boots ws (withSync s1 s2 st) :=
  ⟨h.boot, h.rest⟩

/-- The boot takes `onClock` clocks. -/
theorem Boots.length {ws : List (BitVec 7 × Word)} {st : ChipState} (h : Boots ws st) (m : Nat) (o : ChipOut) :
    (outsBefore ws m o).length = onClock ws m := by
  have := (chipBoot_blind h.eq).1
  rw [length_session] at this
  rw [outsBefore, bootOuts, List.length_append, this, List.length_replicate, onClock]; omega

/-- `onPins_run` when nothing is sent after the machines are on. The model's run starts from `S`,
whatever is in its synchronizer, with the environment `e` that the boot leaves. -/
theorem onPins_collect {ws : List (BitVec 7 × Word)} {st : ChipState} (hL : Boots ws st) {sm : Nat} (hsm : sm < 3) (words : List Word)
    (mask n : Nat) {env e env' : Env} {p : BitVec 20} {S : ChipState}
    (he : beside (outsBefore ws words.length st.outputs) 0 (0, 0, env) = (p, p, e)) (hl : later (onClock ws words.length) e = env')
    (hS : ready st sm words mask = S) (hm : Settles p p S env') :
    (onPins (sessionW ws sm words mask []) n env).1 = outsBefore ws words.length st.outputs ++ (runCollect S env' (3 + n)).1 ∧
      (∀ k, rxOfR (onPins (sessionW ws sm words mask []) n env).2.1.chip k = ((runCollect S env' (3 + n)).2.1.sm k).rx.data) ∧
      (onPins (sessionW ws sm words mask []) n env).2.1.chip.top.ch_irq_0 = (runCollect S env' (3 + n)).2.1.shared.irq ∧
      later (onClock ws words.length) (onPins (sessionW ws sm words mask []) n env).2.2 = (runCollect S env' (3 + n)).2.2 := by
  have h := onPins_run hL.eq hL.rest ⟨sm, hsm⟩ words mask [] n he
  have hlen : (bootOuts (bootRuns ws) words.length st.outputs).length = onClock ws words.length := hL.length _ _
  dsimp only at h
  rw [hlen, hl, hS] at h
  rw [runOps_nil, show 3 + n = 2 + (1 + n) by omega, hm] at h
  rw [show 3 + n = 2 + (1 + n) by omega]
  exact h

/-- `onPins_collect` for a device that the boot doesn't disturb: every output of the boot satisfies
`quiet`, and beside such an output the device doesn't change. -/
theorem onPins_peer {ws : List (BitVec 7 × Word)} {st : ChipState} (hL : Boots ws st) {sm : Nat} (hsm : sm < 3) (words : List Word)
    (mask n : Nat) {env : Env} {S : ChipState} (quiet : ChipOut → Bool) (hq : ((bootRuns ws ++ [(1, st.outputs)]).all fun x => quiet x.2) = true)
    (hc : ∀ c o, env.pads c o = env.pads 0 o) (h : ∀ o, quiet o = true → (env.pads 0 o).2 = env) (hl : ∀ k, later k env = env)
    (hS : ready st sm words mask = S) (hm : Settles (env.pads 0 st.outputs).1 (env.pads 0 st.outputs).1 S env) :
    (onPins (sessionW ws sm words mask []) n env).1 = outsBefore ws words.length st.outputs ++ (runCollect S env (3 + n)).1 ∧
      (∀ k, rxOfR (onPins (sessionW ws sm words mask []) n env).2.1.chip k = ((runCollect S env (3 + n)).2.1.sm k).rx.data) ∧
      (onPins (sessionW ws sm words mask []) n env).2.1.chip.top.ch_irq_0 = (runCollect S env (3 + n)).2.1.shared.irq ∧
      later (onClock ws words.length) (onPins (sessionW ws sm words mask []) n env).2.2 = (runCollect S env (3 + n)).2.2 := by
  rw [List.all_append, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hq
  exact onPins_collect hL hsm words mask n
    (beside_peer (S := (· = env)) rfl (fun c e he x hx => by rw [he, hc]; exact h _ (hq.1 x hx))
      (fun c e he => by rw [he, hc]; exact Prod.ext rfl (h _ (hq.2 _ List.mem_cons_self)))) (hl _) hS hm

/-- `onPins_collect` for a stimulus that holds every pad high until the machines are on. -/
theorem onPins_stim {ws : List (BitVec 7 × Word)} {st : ChipState} (hL : Boots ws st) {sm : Nat} (hsm : sm < 3) (words : List Word)
    (mask n : Nat) {s s' : List (Nat × BitVec 20)} {S : ChipState} (hs : highUntil (onClock ws words.length) s = true)
    (hl : s.map (fun x => (x.1 - onClock ws words.length, x.2)) = s') (hS : ready st sm words mask = S)
    (hm : Settles (UartTx.idlePads st.outputs) (UartTx.idlePads st.outputs) S (.stimulus s')) :
    (onPins (sessionW ws sm words mask []) n (.stimulus s)).1 =
        outsBefore ws words.length st.outputs ++ (runCollect S (.stimulus s') (3 + n)).1 ∧
      (∀ k, rxOfR (onPins (sessionW ws sm words mask []) n (.stimulus s)).2.1.chip k = ((runCollect S (.stimulus s') (3 + n)).2.1.sm k).rx.data) ∧
      (onPins (sessionW ws sm words mask []) n (.stimulus s)).2.1.chip.top.ch_irq_0 = (runCollect S (.stimulus s') (3 + n)).2.1.shared.irq := by
  have h := onPins_collect hL hsm words mask n (env' := .stimulus s')
    (beside_high (by rw [show (bootOuts (bootRuns ws) words.length st.outputs).length = onClock ws words.length from hL.length _ _]; exact hs))
    (by rw [← hl]; rfl) hS hm
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- `onPins_collect` for a chip with outputs wired back to its inputs (`Env.loopback`). -/
theorem onPins_loop {ws : List (BitVec 7 × Word)} {st : ChipState} (hL : Boots ws st) {sm : Nat} (hsm : sm < 3) (words : List Word)
    (mask n : Nat) (pairs : List (Nat × Nat)) {S : ChipState} (hS : ready st sm words mask = S)
    (hm : Settles ((Env.loopback pairs).pads 0 st.outputs).1 ((Env.loopback pairs).pads 0 st.outputs).1 S (.loopback pairs)) :
    (onPins (sessionW ws sm words mask []) n (.loopback pairs)).1 =
        outsBefore ws words.length st.outputs ++ (runCollect S (.loopback pairs) (3 + n)).1 ∧
      (∀ k, rxOfR (onPins (sessionW ws sm words mask []) n (.loopback pairs)).2.1.chip k =
        ((runCollect S (.loopback pairs) (3 + n)).2.1.sm k).rx.data) ∧
      (onPins (sessionW ws sm words mask []) n (.loopback pairs)).2.1.chip.top.ch_irq_0 =
        (runCollect S (.loopback pairs) (3 + n)).2.1.shared.irq := by
  have h := onPins_collect hL hsm words mask n (beside_loopback (fun _ _ => rfl) _ _ _) rfl hS hm
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-! ## One evaluation for every `b`

When the words of a session and the device depend on a byte `b`, all 256 sessions are one run of the
packed simulator (`Lanes.check … = true`) from the chip that is `ready`. That's for the sessions
whose run isn't in `Corollary.Proofs` already. -/

/-- A write that the packed simulator knows, for each `b`: a word for a TX FIFO, which may depend on
`b`, or an instruction for a machine. -/
inductive LaneW (w : Nat) where
  | push (sm : Fin 3) (f : BitVec w → Word)
  | exec (sm : Fin 3) (v : Word)

/-- A write of `LaneW` in the lane of `b`, as the register and the word that the host writes. -/
def LaneW.at {w : Nat} (b : BitVec w) : LaneW w → BitVec 7 × Word
  | .push sm f => (Reg.txf sm, f b)
  | .exec sm v => (Reg.smInstr sm, v)

/-- The writes `l` in all lanes at once, in frames that begin at clock `k`, each with the clock in
which it takes effect. For one lane this is `writesAt`. -/
def actsAt {w : Nat} : Nat → List (LaneW w) → List (Nat × Lanes.HostAct)
  | _, [] => []
  | k, .push sm f :: l => (k + 322, .push sm (Lanes.words f)) :: actsAt (k + 326) l
  | k, .exec sm v :: l => (k + 322, .exec sm v) :: actsAt (k + 326) l

/-- In the lane of `b`, `actsAt` gives the writes for `b`, in the same clocks as `writesAt`. -/
theorem actsAt_at {w : Nat} (b : BitVec w) : ∀ (l : List (LaneW w)) (k : Nat),
    ((actsAt k l).map fun x => (x.1, x.2.at b.toNat)) = writesAt k (l.map (·.at b))
  | [], _ => rfl
  | .push sm f :: l, k => by
      rw [actsAt, List.map_cons, actsAt_at b l, List.map_cons, writesAt]
      show (k + 322, HostOp.write (Reg.txf sm) (Lanes.get 32 (Lanes.words f) b.toNat)) :: _ = _
      rw [Lanes.get_words]; rfl
  | .exec sm v :: l, k => by
      rw [actsAt, List.map_cons, actsAt_at b l, List.map_cons, writesAt]; rfl

/-- **A session for every `b`, from one evaluation.** The host sends the writes `ws`, queues `words`
for machine `sm`, switches the machines of `mask` on, sends the writes `after`, and leaves the port
alone for `n` clocks. If the check holds, then `P b` is true of the outputs from the clock in which
the machines are on, of the chip at the end, whose RX FIFOs and interrupt flags are those of the
Verilog, and of the device. -/
theorem onPins_all {w : Nat} {ws : List (BitVec 7 × Word)} {st : ChipState} (hL : Boots ws st) (sm : Fin 3)
    (words : List (BitVec w → Word)) (mask : Fin 16) (after : List (LaneW w)) (n : Nat) {p : BitVec 20} {env env' : BitVec w → Env}
    (he : ∀ b, beside (outsBefore ws words.length st.outputs) 0 (0, 0, env b) = (p, p, env b))
    (hl : ∀ b, later (onClock ws words.length) (env b) = env' b)
    {peer : Lanes.Peer} (hp : ∀ b : BitVec w, peer.at (fun _ => []) b.toNat = env' b) {segs : List (List (Nat × Nat))}
    {P : BitVec w → List (Nat × ChipOut × BitVec 20) → ChipState → Env → Bool}
    (h : Lanes.check (2 ^ w) (withSync p p (enable st mask)) (fun _ => []) (fun _ => 3 + (326 * after.length + n)) segs
      [Lanes.start w (withSync p p (enable st mask)) (words.map fun f => (sm, f)) peer (.ops (actsAt 3 after))] (List.range (2 ^ w))
      (fun a r x => P (BitVec.ofNat w a) r x.st x.env) = true) (b : BitVec w) :
    let run := onPins (sessionW ws sm (words.map (· b)) mask (after.map (·.at b))) n (env b)
    ∃ r st', run.1 = outsBefore ws words.length st.outputs ++ (Lanes.expand r).map (·.1) ∧
      (∀ k, rxOfR run.2.1.chip k = (st'.sm k).rx.data) ∧ run.2.1.chip.top.ch_irq_0 = st'.shared.irq ∧
      P b r st' (later (onClock ws words.length) run.2.2) = true := by
  have hsz := (atRest_iff.mp hL.rest).1
  have hst : ∀ b : BitVec w, (words.map fun f => (sm, f)).foldl (fun st x => push st x.1 (x.2 b)) (withSync p p (enable st mask)) =
      withSync p p (ready st sm (words.map (· b)) mask) := fun b => by
    rw [← ready_sync, ready_eq sm mask _ (show (withSync p p st).sms.size = numSM from hsz),
      show enable (withSync p p st) mask = withSync p p (enable st mask) from hostWrite_sync _ _ _ _ _, List.foldl_map, List.foldl_map]
  obtain ⟨r, h1, h2⟩ := Lanes.ops_all (N := fun _ => 3 + (326 * after.length + n)) (sched := fun _ => []) (P := P)
    (show (withSync p p (enable st mask)).sms.size = numSM by rw [Lanes.enable_eq hsz]; exact hsz) h hst hp (actsAt_at · after 3) b
  have hr := onPins_run hL.eq hL.rest sm (words.map (· b)) mask (after.map (·.at b)) n (env := env b) (env' := env b) (p := p) (q := p)
    (by rw [List.length_map]; exact he b)
  dsimp only at hr
  rw [List.length_map, List.length_map, show (bootOuts (bootRuns ws) words.length st.outputs).length = onClock ws words.length from
    hL.length _ _, hl b] at hr
  intro run
  have e : run = onPins (sessionW ws sm (words.map (· b)) mask (after.map (·.at b))) n (env b) := rfl
  rw [e]
  exact ⟨r, _, hr.1.trans (congrArg (_ ++ ·) h1), hr.2.1, hr.2.2.1, by rw [hr.2.2.2]; exact h2⟩

end Rtl.Chip
