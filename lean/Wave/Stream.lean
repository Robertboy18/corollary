import Wave.Frames
import Rtl.ChipP

/-!
# Repeated frames at the RTL pins

`Drawing.frames_on_pins` carries `Drawing.Again.stream` over to the Verilog in `src/`. From reset,
the host loads a program over the SPI pins and switches the machine on. After that it writes words,
reads what has come in and rests, in any order, any number of times and for any number of clocks.
`Drawing.Repeats` says in full what the pins do then.
-/

namespace Wave

open Corollary Corollary.Lanes Corollary.Proofs Rtl Rtl.Chip

/-! ## Host operations, clock by clock -/

/-- The chip in clock `t` of the host operations `ops`, which begin in clock `k` with the chip `st`,
beside the stimulus `s`. -/
def during (ops : List (Option HostOp)) (k : Nat) (st : ChipState) (s : List (Nat × BitVec 20)) (t : Nat) : ChipState :=
  (runL (ops.take t) k st (.stimulus s)).2.1

/-- A run doesn't change its stimulus. -/
theorem runL_env (s : List (Nat × BitVec 20)) : ∀ (ops : List (Option HostOp)) (k : Nat) (st : ChipState), (runL ops k st (.stimulus s)).2.2 = .stimulus s
  | [], _, _ => rfl
  | _ :: ops, k, _ => runL_env s ops (k + 1) _

/-- The chips of `during` are a run, as `Wave.Follow` wants it. -/
theorem during_runs (ops : List (Option HostOp)) (k : Nat) (st : ChipState) (s : List (Nat × BitVec 20)) :
    Runs (during ops k st s) (fun t => ops[t]?.getD none) (padOf (s.map fun x => (x.1 - k, x.2))) ops.length := fun t ht => by
  have hp : ∀ o, padOf (s.map fun x => (x.1 - k, x.2)) t o = padOf s (k + t) o := fun o => by
    have := congrArg Prod.fst (pads_later k (.stimulus s) t o)
    exact this
  rw [hp]
  show (runL (ops.take (t + 1)) k st (.stimulus s)).2.1 =
    ((during ops k st s t).step (padOf s (k + t) (during ops k st s t).outputs) (ops[t]?.getD none)).1
  rw [List.take_add_one, List.getElem?_eq_getElem ht, runL_append, runL_env, List.length_take_of_le (Nat.le_of_lt ht)]
  rfl

/-- What `runL` gives as the outputs of clock `t` are the outputs of the chip `during` in that
clock. -/
theorem during_out {ops : List (Option HostOp)} {k : Nat} {st : ChipState} {s : List (Nat × BitVec 20)} {t : Nat} (ht : t < ops.length) :
    (runL ops k st (.stimulus s)).1[t]? = some (during ops k st s t).outputs := by
  have hl : (runL (ops.take t) k st (.stimulus s)).1.length = t := by rw [length_runL, List.length_take_of_le (Nat.le_of_lt ht)]
  conv => lhs; rw [← List.take_append_drop t ops]
  rw [runL_append, List.getElem?_append_right (by rw [hl]; exact Nat.le_refl t), hl, Nat.sub_self, List.drop_eq_getElem_cons ht]
  rfl

/-- The words that the host takes from the RX FIFO of machine `m` during `ops`. -/
def takes (m : Fin 3) (s : List (Nat × BitVec 20)) : List (Option HostOp) → Nat → ChipState → List Word
  | [], _, _ => []
  | op :: ops, k, st => took m (st.sm m) op ++ takes m s ops (k + 1) (st.step (padOf s k st.outputs) op).1

/-- The words that the host takes during two lists of operations, one after the other, are those of
the first and then those of the second. -/
theorem takes_append (m : Fin 3) (s : List (Nat × BitVec 20)) : ∀ (a b : List (Option HostOp)) (k : Nat) (st : ChipState),
    takes m s (a ++ b) k st = takes m s a k st ++ takes m s b (k + a.length) (runL a k st (.stimulus s)).2.1
  | [], _, _, _ => rfl
  | op :: a, b, k, st => by
      rw [List.cons_append, takes, takes, takes_append m s a b, List.append_assoc, List.length_cons, show k + 1 + a.length = k + (a.length + 1) by omega]
      rfl

/-- A host that doesn't read takes no words. -/
theorem takes_nothing (m : Fin 3) (s : List (Nat × BitVec 20)) : ∀ (ops : List (Option HostOp)) (k : Nat) (st : ChipState),
    (∀ op ∈ ops, ∀ a, op ≠ some (.read a)) → takes m s ops k st = []
  | [], _, _, _ => rfl
  | op :: ops, k, st, h => by
      rw [takes, takes_nothing m s ops _ _ fun o ho => h o (List.mem_cons_of_mem _ ho), List.append_nil]
      cases op with
      | none => rfl
      | some op => cases op with
        | write a v => rfl
        | read a => exact absurd rfl (h _ List.mem_cons_self a)

/-- `takes` for the operations `ops` is `taken` for the run `during ops`. -/
theorem taken_during (m : Fin 3) (s : List (Nat × BitVec 20)) : ∀ (ops : List (Option HostOp)) (k : Nat) (st : ChipState),
    taken m (during ops k st s) (fun t => ops[t]?.getD none) 0 ops.length = takes m s ops k st
  | [], _, _ => rfl
  | op :: ops, k, st => by
      have e1 : (fun j => during (op :: ops) k st s (0 + 1 + j)) = during ops (k + 1) (st.step (padOf s k st.outputs) op).1 s := by
        funext j; rw [show 0 + 1 + j = j + 1 by omega]; rfl
      have e2 : (fun j => (op :: ops)[0 + 1 + j]?.getD none) = fun j => ops[j]?.getD none := by
        funext j; rw [show 0 + 1 + j = j + 1 by omega]; rfl
      rw [List.length_cons, Nat.add_comm, taken_add, takes, ← taken_during m s ops, ← taken_from m _ _ (0 + 1), e1, e2]
      congr 1
      exact List.append_nil _

/-- The words among `ops`, which begin in clock `k`, each with the clock from which on the machine
can see it. -/
def comes : Nat → List (Option HostOp) → List (Nat × Word)
  | _, [] => []
  | k, op :: ops => (put op).map (fun v => (k + 1, v)) ++ comes (k + 1) ops

/-- `comes` and `arriving` give the same words for the operations `ops`, with the same clocks. -/
theorem arriving_comes (ops : List (Option HostOp)) : arriving (fun t => ops[t]?.getD none) ops.length = comes 0 ops := by
  have key : ∀ (ops : List (Option HostOp)) (k : Nat) (g : Nat → Option HostOp), (∀ t, t < ops.length → g (k + t) = ops[t]?.getD none) →
      ((List.range' k ops.length).flatMap fun t => (put (g t)).map fun v => (t + 1, v)) = comes k ops := by
    intro ops
    induction ops with
    | nil => intro k g _; rfl
    | cons op ops ih =>
        intro k g h
        have h0 : g k = op := h 0 (Nat.zero_lt_succ _)
        rw [List.length_cons, List.range'_succ, List.flatMap_cons, comes, h0, ih (k + 1) g fun t ht => by
          rw [show k + 1 + t = k + (t + 1) by omega, h (t + 1) (Nat.succ_lt_succ ht)]; rfl]
  exact key ops 0 _ fun t _ => by rw [Nat.zero_add]

/-- The words among two lists of operations, one after the other, are those of the first and then
those of the second. -/
theorem comes_append : ∀ (a b : List (Option HostOp)) (k : Nat), comes k (a ++ b) = comes k a ++ comes (k + a.length) b
  | [], _, _ => rfl
  | op :: a, b, k => by
      rw [List.cons_append, comes, comes, comes_append a b, List.append_assoc, List.length_cons, show k + 1 + a.length = k + (a.length + 1) by omega]

/-- A host that rests writes no words. -/
theorem comes_rest : ∀ (n k : Nat), comes k (List.replicate n none) = []
  | 0, _ => rfl
  | n + 1, k => comes_rest n (k + 1)

/-! ## Sessions -/

/-- What a host may do beside machine `m`: write words for it, read its RX FIFO or a register that
no FIFO is behind, but not GPIO_IN, and rest. -/
def okAct (m : Fin 3) : SpiAct → Bool
  | .write a _ => decide (a = Reg.txf m)
  | .read a => fair m (some (.read a)) && decide (a ≠ Reg.gpioIn)
  | .rest _ => true

/-- The clocks that the acts `xs` take: 326 for a write or a read. -/
def lasting : List SpiAct → Nat
  | [] => 0
  | .rest n :: xs => n + lasting xs
  | _ :: xs => 326 + lasting xs

/-- The words that the acts `xs` send, each with the clock from which on the machine can see it,
when the first act begins in clock `k`. A word is there 323 clocks after the beginning of its
write. -/
def arrivals : Nat → List SpiAct → List (Nat × Word)
  | _, [] => []
  | k, .write _ v :: xs => (k + 323, v) :: arrivals (k + 326) xs
  | k, .read _ :: xs => arrivals (k + 326) xs
  | k, .rest n :: xs => arrivals (k + n) xs

/-- If the first act begins in clock `k`, no word is there before clock `k + 323`. -/
theorem arrivals_late : ∀ (xs : List SpiAct) (k : Nat), ∀ x ∈ arrivals k xs, k + 323 ≤ x.1
  | [], _, _, h => absurd h List.not_mem_nil
  | .write _ v :: xs, k, x, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_refl _
      · have := arrivals_late xs (k + 326) x h; omega
  | .read _ :: xs, k, x, h => by have := arrivals_late xs (k + 326) x h; omega
  | .rest n :: xs, k, x, h => by have := arrivals_late xs (k + n) x h; omega

/-- **Words over SPI are at least 326 clocks apart**, because the host sends one after the other. -/
theorem arrivals_apart : ∀ (xs : List SpiAct) (k i : Nat), i + 1 < (arrivals k xs).length →
    ((arrivals k xs).map (·.1)).getD i 0 + 326 ≤ ((arrivals k xs).map (·.1)).getD (i + 1) 0
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | .read _ :: xs, k, i, h => arrivals_apart xs (k + 326) i h
  | .rest n :: xs, k, i, h => arrivals_apart xs (k + n) i h
  | .write _ v :: xs, k, i + 1, h => arrivals_apart xs (k + 326) i (Nat.lt_of_succ_lt_succ h)
  | .write _ v :: xs, k, 0, h => by
      have h0 : 0 < (arrivals (k + 326) xs).length := Nat.lt_of_succ_lt_succ h
      have h1 := arrivals_late xs (k + 326) _ (List.getElem_mem h0)
      show k + 323 + 326 ≤ ((arrivals (k + 326) xs).map (·.1)).getD 0 0
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h0]
      show k + 323 + 326 ≤ (arrivals (k + 326) xs)[0].1
      omega

/-- Of the values `vs` that the reads of a session give, one for each read, those for register
`a`. -/
def readsOf {α : Type} (a : BitVec 7) : List SpiAct → List α → List α
  | .read b :: xs, v :: vs => if b = a then v :: readsOf a xs vs else readsOf a xs vs
  | .write _ _ :: xs, vs => readsOf a xs vs
  | .rest _ :: xs, vs => readsOf a xs vs
  | _, _ => []

/-- It doesn't matter whether a function is applied to the values before `readsOf` or after it. -/
theorem readsOf_map {α β : Type} (g : α → β) (a : BitVec 7) : ∀ (xs : List SpiAct) (vs : List α), readsOf a xs (vs.map g) = (readsOf a xs vs).map g
  | [], _ => by simp [readsOf]
  | .write _ _ :: xs, vs => by simp only [readsOf]; exact readsOf_map g a xs vs
  | .rest _ :: xs, vs => by simp only [readsOf]; exact readsOf_map g a xs vs
  | .read b :: xs, [] => by simp [readsOf]
  | .read b :: xs, v :: vs => by
      simp only [List.map_cons, readsOf, readsOf_map g a xs vs]
      split <;> rfl

/-- The acts take `lasting` clocks. -/
theorem length_acts : ∀ xs : List SpiAct, (xs.flatMap SpiAct.ops).length = lasting xs
  | [] => rfl
  | x :: xs => by
      rw [List.flatMap_cons, List.length_append, length_acts xs]
      cases x with
      | rest n => simp only [SpiAct.ops, List.length_replicate, lasting]
      | _ => simp only [SpiAct.ops, List.length_append, List.length_replicate, List.length_cons, List.length_nil, lasting]

/-- The words of the acts come at the clocks `arrivals`. -/
theorem comes_acts : ∀ (xs : List SpiAct) (k : Nat), comes k (xs.flatMap SpiAct.ops) = arrivals k xs
  | [], _ => rfl
  | x :: xs, k => by
      rw [List.flatMap_cons, comes_append, comes_acts xs]
      cases x with
      | rest n => simp only [SpiAct.ops, comes_rest, List.length_replicate, List.nil_append, arrivals]
      | write a v =>
          simp only [SpiAct.ops, comes_append, comes_rest, List.length_append, List.length_replicate, List.length_cons, List.length_nil, List.nil_append,
            arrivals, comes, put, List.map_nil, List.map_cons, List.append_nil, List.cons_append]
      | read a =>
          simp only [SpiAct.ops, comes_append, comes_rest, List.length_append, List.length_replicate, List.length_cons, List.length_nil, List.nil_append,
            arrivals, comes, put, List.map_nil]

/-- All that the acts do is `fair`. -/
theorem fair_acts {m : Fin 3} : ∀ {xs : List SpiAct}, xs.all (okAct m) = true → ∀ op ∈ xs.flatMap SpiAct.ops, fair m op = true := by
  intro xs h op hop
  obtain ⟨x, hx, hop⟩ := List.mem_flatMap.mp hop
  have h1 := List.all_eq_true.mp h x hx
  cases x with
  | rest n => rw [(List.mem_replicate.mp hop).2]; rfl
  | write a v =>
      simp only [SpiAct.ops, List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hop
      rcases hop with (⟨-, rfl⟩ | rfl) | rfl | rfl | rfl
      · rfl
      · exact h1
      all_goals rfl
  | read a =>
      simp only [SpiAct.ops, List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hop
      rcases hop with (⟨-, rfl⟩ | rfl) | ⟨-, rfl⟩
      · rfl
      · exact (Bool.and_eq_true _ _ ▸ h1).1
      · rfl

/-- What the host takes from the RX FIFO is what its reads of that register return. -/
theorem takes_acts (m : Fin 3) (s : List (Nat × BitVec 20)) : ∀ (xs : List SpiAct) (k : Nat) (st : ChipState),
    takes m s (xs.flatMap SpiAct.ops) k st = readsOf (Reg.rxf m) xs (readsM xs k st (.stimulus s))
  | [], _, _ => rfl
  | x :: xs, k, st => by
      have ih := takes_acts m s xs (k + x.ops.length) (runL x.ops k st (.stimulus s)).2.1
      rw [List.flatMap_cons, takes_append, ih]
      have quiet : ∀ (n k : Nat) (st : ChipState), takes m s (List.replicate n none) k st = [] := fun n k st =>
        takes_nothing m s _ k st fun op ho a => by rw [(List.mem_replicate.mp ho).2]; exact nofun
      cases x with
      | rest n =>
          have e : readsM (.rest n :: xs) k st (.stimulus s) = readsM xs (k + (SpiAct.rest n).ops.length) (runL (SpiAct.rest n).ops k st (.stimulus s)).2.1
              (runL (SpiAct.rest n).ops k st (.stimulus s)).2.2 := rfl
          rw [e, runL_env, readsOf, show (SpiAct.rest n).ops = List.replicate n none from rfl, quiet, List.nil_append]
      | write a v =>
          have e : readsM (.write a v :: xs) k st (.stimulus s) = readsM xs (k + (SpiAct.write a v).ops.length)
              (runL (SpiAct.write a v).ops k st (.stimulus s)).2.1 (runL (SpiAct.write a v).ops k st (.stimulus s)).2.2 := rfl
          rw [e, runL_env, readsOf, takes_nothing m s (SpiAct.write a v).ops k st fun op ho b => ?_, List.nil_append]
          simp only [SpiAct.ops, List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with (⟨-, rfl⟩ | rfl) | rfl | rfl | rfl <;> exact fun h => by simp at h
      | read a =>
          have e : readsM (.read a :: xs) k st (.stimulus s) = ((runL (List.replicate 66 none) k st (.stimulus s)).2.1.hostRead a).1 ::
              readsM xs (k + (SpiAct.read a).ops.length) (runL (SpiAct.read a).ops k st (.stimulus s)).2.1
                (runL (SpiAct.read a).ops k st (.stimulus s)).2.2 := rfl
          rw [e, runL_env, readsOf]
          generalize readsOf (Reg.rxf m) xs (readsM xs _ _ _) = R
          rw [show (SpiAct.read a).ops = List.replicate 66 none ++ ([some (.read a)] ++ List.replicate 259 none) from List.append_assoc .., takes_append,
            quiet, List.nil_append, takes_append, quiet, List.append_nil]
          generalize (runL (List.replicate 66 none) k st (.stimulus s)).2.1 = t
          show (took m (t.sm m) (some (.read a)) ++ []) ++ R = _
          rw [List.append_nil]
          simp only [took]
          by_cases ha : a = Reg.rxf m
          · subst ha
            have hp : (t.hostRead (Reg.rxf m)).1 = (t.sm m).rx.peek := by
              rw [hostRead_rxf t m m.isLt]
              split
              · rename_i he
                rw [show (t.sm m).rx.peek = 0 from by simp [Fifo.peek, List.isEmpty_iff.mp he]]
              · rfl
            simp only [ite_true, hp]
            rfl
          · simp only [ha, ite_false, List.nil_append]

/-- From reset: the writes `ws`, the write that switches the machines of `mask` on, and then
`xs`. -/
def bootThen (ws : List (BitVec 7 × Word)) (mask : Nat) (xs : List SpiAct) : List SpiAct :=
  ws.map (fun w => .write w.1 w.2) ++ .write Reg.ctrl (BitVec.ofNat 32 mask) :: xs

/-- The chip in the clock in which the machines of `mask` are on, when the words `vs` for machine
`m` were queued before. -/
def primed (st : ChipState) (m : Fin 3) (vs : List Word) (mask : Nat) : ChipState :=
  ready (withSync (UartTx.idlePads st.outputs) (UartTx.idlePads st.outputs) st) m vs mask

/-- The session up to the clock in which the machines are on, and the rest. -/
theorem boot_split {ws : List (BitVec 7 × Word)} {st : ChipState} (hb : Boots ws st) (m : Fin 3) (vs : List Word) (mask : Nat)
    {s : List (Nat × BitVec 20)} (hs : highUntil (onClock ws vs.length) s = true) (xs : List SpiAct) :
    ∃ b : List (Option HostOp), (bootThen (ws ++ txW m vs) mask xs).flatMap SpiAct.ops = b ++ (List.replicate 3 none ++ xs.flatMap SpiAct.ops) ∧
      b.length = onClock ws vs.length ∧ (∀ op ∈ b, ∀ a, op ≠ some (.read a)) ∧
      runL b 0 {} (.stimulus s) = (outsBefore ws vs.length st.outputs, primed st m vs mask, .stimulus s) := by
  have hlen : (outsBefore ws vs.length st.outputs).length = onClock ws vs.length := hb.length vs.length _
  obtain ⟨hl, hB⟩ := boot_blind (sm := m) hb.eq (show atRest (withSync 0 0 st) = true from hb.rest) vs mask
  refine ⟨_, ?_, hl.symm.trans hlen, ?_, ?_⟩
  · generalize ws ++ txW m vs = l
    have e : (l.map fun w => SpiAct.write w.1 w.2).flatMap SpiAct.ops = sessionOps l := List.flatMap_map ..
    rw [bootThen, List.flatMap_append, e, List.flatMap_cons]
    simp only [SpiAct.ops]
    generalize List.replicate 322 (none : Option HostOp) = l
    simp only [List.append_assoc]
    rfl
  · generalize ws ++ txW m vs = l
    intro op ho a
    simp only [sessionOps, List.mem_append, List.mem_flatMap, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with ⟨w, -, (⟨-, rfl⟩ | rfl) | rfl | rfl | rfl⟩ | ⟨-, rfl⟩ | rfl <;> exact fun h => by simp at h
  · have hB := hB 0 (0, 0, .stimulus s)
    have e1 : beside (bootOuts (bootRuns ws) vs.length st.outputs) 0 (0, 0, .stimulus s) =
        (UartTx.idlePads st.outputs, UartTx.idlePads st.outputs, .stimulus s) :=
      beside_high (by rw [show (bootOuts (bootRuns ws) vs.length st.outputs).length = _ from hlen]; exact hs)
    have e2 : enable (vs.foldl (fun st w => push st m w) (withSync 0 0 st)) mask = withSync 0 0 (ready st m vs mask) := ready_sync 0 0 st m vs mask
    have e3 : primed st m vs mask = withSync (UartTx.idlePads st.outputs) (UartTx.idlePads st.outputs) (ready st m vs mask) := ready_sync _ _ st m vs mask
    dsimp only at hB
    rw [show (withSync 0 0 {} : ChipState) = {} from rfl, show (withSync 0 0 st).outputs = st.outputs from rfl, e1, e2] at hB
    rw [e3]
    exact hB

/-- **From reset to the end of a session.** After the writes `ws`, the words `vs` and the switch the
netlists do what the model does from there on, with the host operations `ops` of the acts `xs`: the
outputs, the machines at the end, and what the host sees in its reads. -/
theorem bootThen_run {ws : List (BitVec 7 × Word)} {st : ChipState} (hb : Boots ws st) (m : Fin 3) (vs : List Word) (mask : Nat)
    {s : List (Nat × BitVec 20)} (hs : highUntil (onClock ws vs.length) s = true) {xs : List SpiAct} (hx : ∀ a, SpiAct.read a ∈ xs → a ≠ Reg.gpioIn)
    {ops : List (Option HostOp)} (hops : ops = List.replicate 3 none ++ xs.flatMap SpiAct.ops) :
    let acts := bootThen (ws ++ txW m vs) mask xs
    let run := loopF (acts.flatMap SpiAct.wave) 0 resetF (.stimulus s)
    let r := runL ops (onClock ws vs.length) (primed st m vs mask) (.stimulus s)
    run.1 = outsBefore ws vs.length st.outputs ++ r.1 ∧ (∀ k, (absR run.2.1.chip).sm k = r.2.1.sm k) ∧
      seesF acts 0 resetF (.stimulus s) = (readsM acts 0 {} (.stimulus s)).map onMiso := by
  obtain ⟨b, b1, b2, -, b4⟩ := boot_split hb m vs mask hs xs
  rw [← hops] at b1
  clear hops
  generalize onClock ws vs.length = K at *
  generalize primed st m vs mask = F at *
  generalize ws ++ txW m vs = l at *
  obtain ⟨a1, a2, -, a4⟩ := acts_eq (bootThen l mask xs) 0 resetF {} (.stimulus s) between_reset fun a ha => by
    rcases List.mem_append.mp ha with h1 | h1
    · obtain ⟨w, -, hw⟩ := List.mem_map.mp h1; exact absurd hw (by simp)
    · rcases List.mem_cons.mp h1 with h1 | h1
      · exact absurd h1 (by simp)
      · exact hx a h1
  rw [b1, runL_append, b4, b2, Nat.zero_add] at a1 a2
  intro acts run r
  have a2 : Between run.2.1 r.2.1 := a2
  exact ⟨a1, fun k => sm_eq a2.holds k, a4⟩

/-- **A session is a run of the model.** After the writes `ws`, the words `vs` for machine `m` and
the switch, the host does `xs`, all of it beside this machine. From the switch on `A t` is the chip
of the model in clock `t`, and `ops t` is what the host does in this clock. The Verilog shows the
outputs of `A` and ends with its machine `m`. The words that the host writes are the `arrivals` of
`xs`. What the host sees on MISO in its reads of the RX FIFO, with what is still in there at the
end, is what `A` has given out and what it has left. -/
theorem session_run {ws : List (BitVec 7 × Word)} {st : ChipState} (hb : Boots ws st) (m : Fin 3) (vs : List Word) (mask : Nat) {xs : List SpiAct}
    (hx : xs.all (okAct m) = true) {s : List (Nat × BitVec 20)} (hs : highUntil (onClock ws vs.length) s = true) :
    let acts := bootThen (ws ++ txW m vs) mask xs
    let run := loopF (acts.flatMap SpiAct.wave) 0 resetF (.stimulus s)
    ∃ (A : Nat → ChipState) (ops : Nat → Option HostOp), A 0 = primed st m vs mask ∧
      Runs A ops (padOf (s.map fun x => (x.1 - onClock ws vs.length, x.2))) (3 + lasting xs) ∧ (∀ t, t < 3 + lasting xs → fair m (ops t) = true) ∧
      arriving ops (3 + lasting xs) = arrivals 3 xs ∧
      (∀ t, t < 3 + lasting xs → outIn run.1 (onClock ws vs.length + t) = (A t).outputs) ∧
      (absR run.2.1.chip).sm m = (A (3 + lasting xs)).sm m ∧
      readsOf (Reg.rxf m) acts (seesF acts 0 resetF (.stimulus s)) ++ (rxOfR run.2.1.chip m).map onMiso =
        (taken m A ops 0 (3 + lasting xs) ++ ((A (3 + lasting xs)).sm m).rx.data).map onMiso := by
  obtain ⟨b, b1, b2, b3, b4⟩ := boot_split hb m vs mask hs xs
  have hlen : (outsBefore ws vs.length st.outputs).length = onClock ws vs.length := hb.length vs.length _
  obtain ⟨ops, hops⟩ : ∃ ops, ops = List.replicate 3 none ++ xs.flatMap SpiAct.ops := ⟨_, rfl⟩
  obtain ⟨a1, a2, a4⟩ := bootThen_run hb m vs mask hs (xs := xs) (fun a ha => by
    have := List.all_eq_true.mp hx _ ha
    simp only [okAct, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2) hops
  generalize onClock ws vs.length = K at *
  generalize primed st m vs mask = F at *
  generalize ws ++ txW m vs = l at *
  intro acts run
  have hl : ops.length = 3 + lasting xs := by rw [hops, List.length_append, List.length_replicate, length_acts]
  have last : during ops K F s ops.length = (runL ops K F (.stimulus s)).2.1 := by rw [during, List.take_length]
  have hsm : (absR run.2.1.chip).sm m = (during ops K F s ops.length).sm m := (a2 m).trans (by rw [last])
  rw [← hl]
  refine ⟨during ops K F s, fun t => ops[t]?.getD none, rfl, during_runs ops K F s, fun t ht => ?_, ?_, fun t ht => ?_, hsm, ?_⟩
  · simp only [List.getElem?_eq_getElem ht, Option.getD_some]
    have h0 : ops[t] ∈ List.replicate 3 none ++ xs.flatMap SpiAct.ops := by rw [← hops]; exact List.getElem_mem ht
    rcases List.mem_append.mp h0 with h1 | h1
    · rw [(List.mem_replicate.mp h1).2]; rfl
    · exact fair_acts hx _ h1
  · rw [arriving_comes, hops, comes_append, comes_rest, List.nil_append, List.length_replicate, Nat.zero_add, comes_acts]
  · show run.1[K + t]?.getD _ = _
    rw [show run.1 = _ from a1, List.getElem?_append_right (by rw [hlen]; exact Nat.le_add_right K t), hlen, Nat.add_sub_cancel_left, during_out ht]
    rfl
  · show readsOf (Reg.rxf m) (bootThen l mask xs) (seesF (bootThen l mask xs) 0 resetF (.stimulus s)) ++ _ = _
    rw [a4, readsOf_map, ← takes_acts m s, b1, ← hops, takes_append, takes_nothing m s b _ _ b3, List.nil_append, b4, b2, Nat.zero_add, ← taken_during m s ops,
      rxOfR, hsm, ← List.map_append]

/-! ## A machine that is where it was loaded -/

/-- The chip `F` is `F` but for machine `m`, if no instruction of the host is waiting there. -/
theorem of_self {F : ChipState} {m : Fin 3} (hh : (F.sm m).hostExec = false) : Of F m F := by
  have e : F.sms.setIfInBounds m.val (F.sm m) = F.sms := by
    apply Array.ext
    · simp
    · intro i h1 h2
      rw [Array.getElem_setIfInBounds]
      split
      · rename_i hi
        subst hi
        simp [ChipState.sm, Array.getD, h2]
      · rfl
  refine ⟨?_, hh⟩
  show F = { F with sms := F.sms.setIfInBounds m.val (F.sm m) }
  rw [e]

/-- The machine that was loaded is in the family: every free bit is 0. -/
theorem home_self (F : ChipState) (m : Fin 3) (G : List (List Nat)) (P : Nat) : Home F m G P (F.sm m) F.shared := by
  have e : ∀ k, wordOf (fun _ => false) 32 (homeLevel G P (F.sm m) F.shared k) = regAt (F.sm m) F.shared k := fun k => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have e1 : (homeLevel G P (F.sm m) F.shared k i).at (fun _ => false) = bitAt (F.sm m) F.shared (32 * k + i) := by
      unfold homeLevel; split <;> simp [Level.at]
    rw [getLsbD_wordOf _ _ hi, e1, bitAt, show (32 * k + i) / 32 = k by omega, show (32 * k + i) % 32 = i by omega]
  refine ⟨fun _ => false, ?_, ?_⟩
  · simp only [Similar, homeS, e, regAt]
  · simp only [homeP, e, regAt]

/-! ## The theorem -/

/-- **Frame after frame, on the Verilog.** From reset, the host sends the writes `ws` over the SPI
pins, which load a program, and switches the machines of `mask` on. Then it does `xs`: it writes
words for machine `m`, reads its RX FIFO or other registers (but not GPIO_IN, and not the RX FIFO of
another machine: `okAct`), and rests, in any order and as often and as long as it likes. So it sends
all its words once the machines are on, and none waits in the FIFO by then. The words are those of
the payloads `βs`, and the input pins have the levels of `s`, which are high until the machines are
on.

There are three premises about the session. At its end the debug flags TXOVER, RXUNDER and RXSTALL
of the machine are clear, so nothing was lost. The program is back at its `pull` after the last
frame. And the inputs fit the drawing in the first `T` clocks of every frame. Frame `i` begins in
clock `start i`, which is when the machine finds its word. It looks for one every `div` clocks,
beginning `T` clocks after the start of the frame before. Then this holds:

* Frame `i` is as drawn on every clock of the drawing before frame `i + 1` begins, and in the clock
  in which it does. In the columns of the drawing in which every output is at rest or doesn't
  matter, it's as drawn until the first edge of frame `i + 1` (`Drawing.kept`). All of this is about
  the clocks of the session.
* In all clocks that aren't among the first `T` of a frame the output pins are at the levels of the
  first column.
* What the host sees on MISO in its reads of the RX FIFO, with what is still in there at the end,
  are the words of the frames in order.

So the whole drawing is there if the session lasts until it's over and the next word comes late
enough. The session has to last until the last frame has had its first `T` clocks. If it ends right
then, nothing is said about the clocks of the drawing that would come after them. A host that is
quicker ends a frame with the first edge of the next one. That is `T + d.quiet` clocks after
`start i` at the earliest, if the outputs are at rest in what is left of the drawing by then.
`Piece.Repeats` in `Wave/Meets.lean` says how much of a drawing this can be, given that no two words
over SPI are closer than 326 clocks.

A column with a break mark is as long as one without here (`fun _ => 0`). Breaks of any length are
in `Drawing.on_pins` and in `Hears`. -/
def Drawing.Repeats (d : Drawing) (T div : Nat) (ws : List (BitVec 7 × Word)) (m : Fin 3) (mask : Nat) (f : Nat → Level) (rx : List (Nat → Level)) : Prop :=
  ∀ (xs : List SpiAct) (βs : List (Nat → Bool)) (s : List (Nat × BitVec 20)), xs.all (okAct m) = true →
    (arrivals 3 xs).map (·.2) = βs.map (fun β => wordOf β 32 f) → highUntil (onClock ws 0) s = true →
    let run := loopF ((bootThen ws mask xs).flatMap SpiAct.wave) 0 resetF (.stimulus s)
    let there := fun i => ((arrivals 3 xs).map (·.1)).getD i 0
    let start := fun i => onClock ws 0 + frameAt T div there i
    Clean ((absR run.2.1.chip).sm m) → readyAt T div there βs.length ≤ 3 + lasting xs →
    (∀ i β, βs[i]? = some β → ∀ c t, d.At (fun _ => 0) c t → t < T → d.Allows β c (extAt s (start i + t))) →
    (∀ i β, βs[i]? = some β → ∀ c t, d.At (fun _ => 0) c t → start i + t < onClock ws 0 + (3 + lasting xs) →
      (i + 1 < βs.length → start i + t < start (i + 1) + d.kept c) → d.Shown β c (outIn run.1 (start i + t))) ∧
    (∀ t, t < 3 + lasting xs → (∀ i, i < βs.length → ¬ (start i ≤ onClock ws 0 + t ∧ onClock ws 0 + t < start i + T)) →
      ∀ β, d.Shown β 0 (outIn run.1 (onClock ws 0 + t))) ∧
    readsOf (Reg.rxf m) (bootThen ws mask xs) (seesF (bootThen ws mask xs) 0 resetF (.stimulus s)) ++ (rxOfR run.2.1.chip m).map onMiso =
      βs.flatMap fun β => rx.map fun g => onMiso (wordOf β 32 g)

/-- **One evaluation, any number of frames.** If the writes `ws` load the chip `st`, and
`Drawing.again` holds for it once the host has switched the machines of `mask` on, then the drawing
repeats. -/
theorem Drawing.frames_on_pins {d : Drawing} {P : Nat} {ws : List (BitVec 7 × Word)} {st : ChipState} {m : Fin 3} {mask : Nat} {G : List (List Nat)}
    {T div : Nat} {f : Nat → Level} {rx : List (Nat → Level)} (hb : Boots ws st) (hdiv : ((switched st mask).cfg m).div = div)
    (h : d.again P (switched st mask) m G T f rx = true) : d.Repeats T div ws m mask f rx := by
  subst hdiv
  intro xs βs s hx hw hs
  have h := Drawing.again_spec h
  have a := session_run hb m [] mask hx (s := s) hs
  rw [show ws ++ txW m [] = ws from List.append_nil ws, show primed st m [] mask = switched st mask from (switched_eq st mask).symm, show ([] : List Word).length = 0 from rfl] at a
  obtain ⟨A, ops, a1, a2, a3, a4, a5, a6, a7⟩ := a
  generalize onClock ws 0 = K at *
  generalize switched st mask = F at *
  intro run a start hc hend hin
  have hw' : ∀ i, (arriving ops (3 + lasting xs))[i]? = βs[i]?.map fun β => (a i, wordOf β 32 f) := fun i => by
    rw [a4]
    have h1 := congrArg (fun l : List Word => l[i]?) hw
    simp only [List.getElem?_map] at h1
    cases h2 : (arrivals 3 xs)[i]? with
    | none =>
        rw [h2] at h1
        cases h3 : βs[i]? with
        | none => rfl
        | some β => rw [h3] at h1; exact absurd h1 (by simp)
    | some x =>
        rw [h2] at h1
        cases h3 : βs[i]? with
        | none => rw [h3] at h1; exact absurd h1 (by simp)
        | some β =>
            rw [h3] at h1
            have h4 : x.2 = wordOf β 32 f := Option.some.inj h1
            have h5 : a i = x.1 := by simp [a, List.getD_eq_getElem?_getD, h2]
            show some x = some (a i, wordOf β 32 f)
            rw [h5, ← h4]
  have a0 : Of F m (A 0) ∧ Home F m G P ((A 0).sm m) (A 0).shared ∧ ((A 0).sm m).divCount = 0 ∧ ((A 0).sm m).tx.data = [] ∧ ((A 0).sm m).rx.data = [] := by
    rw [a1]; exact ⟨of_self h.waits.host, home_self F m G P, h.waits.phase, h.waits.tx, h.waits.rx⟩
  obtain ⟨r1, r2, r3⟩ := h.stream a2 a3 a0.1 a0.2.1 a0.2.2.1 a0.2.2.2.1 a0.2.2.2.2 (a6 ▸ hc) hw' hend
    (fun i β hi c t ht hT => by have := hin i β hi c t ht hT; simp only [extAt_later, ← Nat.add_assoc]; exact this)
  refine ⟨fun i β hi c t ht hN hl => ?_, fun t ht hout β => ?_, ?_⟩
  · have hN : K + frameAt T (F.cfg m).div a i + t < K + (3 + lasting xs) := hN
    have hl : i + 1 < βs.length → K + frameAt T (F.cfg m).div a i + t < K + frameAt T (F.cfg m).div a (i + 1) + d.kept c := hl
    show d.Shown β c (outIn run.1 (K + frameAt T (F.cfg m).div a i + t))
    rw [Nat.add_assoc, a5 _ (by omega)]
    exact r1 i β hi c t ht (by omega) fun h => by have := hl h; omega
  · rw [a5 t ht]
    exact r2 t (by omega) (fun i hi hh => hout i hi (by
      have h1 : frameAt T (F.cfg m).div a i ≤ t := hh.1
      have h2 : t < frameAt T (F.cfg m).div a i + T := hh.2
      show K + frameAt T (F.cfg m).div a i ≤ K + t ∧ K + t < K + frameAt T (F.cfg m).div a i + T
      omega)) β
  · rw [a7, r3, List.map_flatMap]
    simp only [List.map_map, Function.comp_def]

end Wave
