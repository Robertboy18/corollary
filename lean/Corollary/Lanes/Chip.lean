import Corollary.Proofs.Harness
import Corollary.Lanes.Machine

/-!
# A chip per lane

`Chip` is the part of the chip that changes while a protocol runs, in every lane at once: the three
machines, the pin registers and the synchronizer. The rest (settings, program memory, which machines
are on, inverted pins) stays the same during a run, so it's an ordinary `ChipState`, called `F`
everywhere here. `Chip.at F c a` is the chip in lane `a`, and `Chip.clock_at` says that a clock of
one packed machine is `ChipState.stepSM` in each lane.
-/

namespace Corollary.Lanes

/-! ## Computing now and not later

Lean's kernel hands over arguments without computing them first. In a run of a few hundred cycles
that would pile up a huge unfinished term. `force` and the functions like it compute a value before
the next function gets it. They don't change any value, and `force_eq` and so on say so. -/

/-- `k n`, with `n` computed first. -/
def force {β : Type _} (n : Nat) (k : Nat → β) : β :=
  match n with
  | 0 => k 0
  | m + 1 => k (Nat.succ m)

/-- `force` doesn't change the value. -/
@[simp] theorem force_eq {β : Type _} (n : Nat) (k : Nat → β) : force n k = k n := by
  cases n <;> rfl

/-- `k b`, with `b` computed first. -/
def forceBool {β : Type _} (b : Bool) (k : Bool → β) : β :=
  match b with
  | true => k true
  | false => k false

/-- `forceBool` doesn't change the value. -/
@[simp] theorem forceBool_eq {β : Type _} (b : Bool) (k : Bool → β) : forceBool b k = k b := by
  cases b <;> rfl

/-- `k v`, with the bit vector `v` computed first. -/
def forceVec {β : Type _} {w : Nat} (v : BitVec w) (k : BitVec w → β) : β :=
  force v.toNat fun m => k (BitVec.ofNat w m)

/-- `forceVec` doesn't change the value. -/
@[simp] theorem forceVec_eq {β : Type _} {w : Nat} (v : BitVec w) (k : BitVec w → β) :
    forceVec v k = k v := by
  simp [forceVec]

/-- `k l`, with the numbers in the list `l` computed first. -/
def forceList {β : Type _} : List Nat → (List Nat → β) → β
  | [], k => k []
  | x :: l, k => force x fun x => forceList l fun l => k (x :: l)

/-- `forceList` doesn't change the value. -/
@[simp] theorem forceList_eq {β : Type _} : ∀ (l : List Nat) (k : List Nat → β), forceList l k = k l
  | [], _ => rfl
  | x :: l, k => by simp [forceList, forceList_eq l]

/-- `k o`, with the instruction in `o`, if there is one, computed first. -/
def forceInstr {β : Type _} (o : Option (BitVec 16)) (k : Option (BitVec 16) → β) : β :=
  match o with
  | none => k none
  | some w => forceVec w fun w => k (some w)

/-- `forceInstr` doesn't change the value. -/
@[simp] theorem forceInstr_eq {β : Type _} (o : Option (BitVec 16)) (k : Option (BitVec 16) → β) :
    forceInstr o k = k o := by
  cases o <;> simp [forceInstr]

/-- `k s`, with every field of the machine computed first. -/
def Mach.norm {β : Type _} (s : Mach) (k : Mach → β) : β :=
  match s with
  | ⟨pc, x, y, isr, osr, isrCnt, osrCnt, delay, ep, he, sd, st, tx, rx, dc, crc, f1, f2, f3, f4⟩ =>
      forceVec pc fun pc => force x fun x => force y fun y => force isr fun isr =>
      force osr fun osr => force isrCnt fun isrCnt => force osrCnt fun osrCnt =>
      force delay fun delay => forceInstr ep fun ep => forceBool he fun he =>
      forceBool sd fun sd => forceBool st fun st => forceList tx fun tx => forceList rx fun rx =>
      force dc fun dc => force crc fun crc => forceBool f1 fun f1 => forceBool f2 fun f2 =>
      forceBool f3 fun f3 => forceBool f4 fun f4 =>
      k ⟨pc, x, y, isr, osr, isrCnt, osrCnt, delay, ep, he, sd, st, tx, rx, dc, crc, f1, f2, f3, f4⟩

/-- `Mach.norm` doesn't change the value. -/
@[simp] theorem Mach.norm_eq {β : Type _} (s : Mach) (k : Mach → β) : s.norm k = k s := by
  cases s; simp [Mach.norm]

/-- `k p`, with every field of the pins computed first. -/
def Pins.norm {β : Type _} (p : Pins) (k : Pins → β) : β :=
  match p with
  | ⟨out, dir, irq⟩ =>
      force out fun out => force dir fun dir => forceVec irq fun irq => k ⟨out, dir, irq⟩

/-- `Pins.norm` doesn't change the value. -/
@[simp] theorem Pins.norm_eq {β : Type _} (p : Pins) (k : Pins → β) : p.norm k = k p := by
  cases p; simp [Pins.norm]

/-! ## The chip -/

/-- The part of `ChipState` that changes during a run, in every lane. -/
structure Chip where
  m0 : Mach
  m1 : Mach
  m2 : Mach
  sh : Pins
  sync1 : Nat
  sync2 : Nat

/-- The chip in lane `a`. What doesn't change during a run comes from `F`. -/
def Chip.at (F : ChipState) (c : Chip) (a : Nat) : ChipState :=
  { F with sms := #[c.m0.at a, c.m1.at a, c.m2.at a], shared := c.sh.at a
           sync1 := get 20 c.sync1 a, sync2 := get 20 c.sync2 a }

/-- The chip `st` in every lane. `u` is the number with a one in each lane (`ones n`). -/
def Chip.of (u : Nat) (st : ChipState) : Chip :=
  { m0 := .of u (st.sm 0), m1 := .of u (st.sm 1), m2 := .of u (st.sm 2), sh := .of u st.shared
    sync1 := rep u st.sync1, sync2 := rep u st.sync2 }

section Correct

variable {n a : Nat}

/-- Words put into every lane are in every lane. -/
theorem map_get_rep (ha : a < n) (l : List Word) :
    (l.map (rep (ones n))).map (get 32 · a) = l := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id l]
  congr 1
  funext v
  exact get_rep (by decide) ha v

/-- A machine put into every lane is in every lane. -/
theorem Mach.at_of (ha : a < n) (s : SMState) : (Mach.of (ones n) s).at a = s := by
  simp only [Mach.of, Mach.at, get_rep (by decide : 32 ≤ 64) ha, map_get_rep ha]

/-- Pins put into every lane are in every lane. -/
theorem Pins.at_of (ha : a < n) (p : Shared) : (Pins.of (ones n) p).at a = p := by
  simp only [Pins.of, Pins.at, get_rep (by decide : 32 ≤ 64) ha]

/-- A chip put into every lane is in every lane. -/
theorem Chip.at_of (ha : a < n) (st : ChipState) (h : st.sms.size = numSM) :
    (Chip.of (ones n) st).at st a = st := by
  have hs : #[st.sm 0, st.sm 1, st.sm 2] = st.sms := by
    apply Array.ext
    · simp [h, numSM]
    · intro i h1 h2
      have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at h1; omega
      rcases this with rfl | rfl | rfl <;> simp [ChipState.sm, Array.getD, h, numSM]
  simp only [Chip.of, Chip.at, Mach.at_of ha, Pins.at_of ha, get_rep (by decide : 20 ≤ 64) ha, hs]

end Correct

/-- The pins as programs see them, in every lane (`ChipState.pinsView`). -/
def Chip.view (u : Nat) (F : ChipState) (c : Chip) : Nat :=
  ((c.sync2 ^^^ rep u F.gpio.inInv) &&& rep u Corollary.Pins.padReadable) |||
    (c.sh.out &&& rep u (Corollary.Pins.existing &&& ~~~Corollary.Pins.padReadable))

/-- In every lane, `rep` has the bits of the word `v`. -/
theorem testBit_rep {n a w i : Nat} (hw : w ≤ 64) (hi : i < 64) (ha : a < n) (v : BitVec w) :
    (rep (ones n) v).testBit (64 * a + i) = v.getLsbD i := by
  have hv : v.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by omega) hw)
  rw [rep, testBit_mul_ones hv hi]
  simp [ha, BitVec.getLsbD]

/-- In a lane, programs see the pins that they see in the model. -/
theorem Chip.view_at {n a : Nat} (ha : a < n) (F : ChipState) (c : Chip) :
    get 32 (c.view (ones n) F) a = (c.at F a).pinsView := by
  have hm : ∀ i, i < 32 → ¬ i < 20 → Corollary.Pins.padReadable.getLsbD i = false := by decide
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [Chip.view, ChipState.pinsView, ChipState.padsSeen, Chip.at, Pins.at, getLsbD_get,
    Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, testBit_rep (by decide : 32 ≤ 64) (by omega : i < 64) ha,
    testBit_rep (by decide : 20 ≤ 64) (by omega : i < 64) ha, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
  by_cases h20 : i < 20
  · simp [h20]
  · simp [hm i hi h20]

/-- One clock of one machine in every lane (`ChipState.stepSM`): the question that it asks, and the
result for an answer. `en` says whether the machine is on. -/
def clock (u : Nat) (cfg : SMConfig) (en : Bool) (smId : Nat) (view : Nat) (fetch : BitVec 5 → Instr)
    (sh : Pins) (s : Mach) : Query × (Bool → Word → Mach × Pins) :=
  if s.hostExec || (en && decide (s.divCount = 0)) then
    let t := tick u cfg smId view fetch sh s
    (t.1, fun b w =>
      let r := t.2 b w
      ({ r.1 with divCount := if en then (if r.1.divCount = 0 then cfg.div - 1 else r.1.divCount - 1)
                              else r.1.divCount }, r.2))
  else (.none, fun _ _ => (if en then { s with divCount := s.divCount - 1 } else s, sh))

/-- In a lane that gives the answer, `clock` is one clock of that lane's machine. -/
theorem clock_at {n a : Nat} (ha : a < n) (cfg : SMConfig) (en : Bool) (smId : Nat) (view : Nat)
    (im : BitVec 5 → BitVec 16) (sh : Pins) (s : Mach) {b : Bool} {w : Word}
    (h : (clock (ones n) cfg en smId view (fun p => decode (im p)) sh s).1.Holds a b w) :
    let r := (clock (ones n) cfg en smId view (fun p => decode (im p)) sh s).2 b w
    let q := if (s.at a).hostExec || (en && decide ((s.at a).divCount = 0)) then
        SM.tick cfg smId ⟨get 32 view a, im⟩ (sh.at a) (s.at a) else (s.at a, sh.at a)
    (r.1.at a, r.2.at a) = ({ q.1 with divCount :=
      if en then (if q.1.divCount = 0 then cfg.div - 1 else q.1.divCount - 1) else q.1.divCount }, q.2) := by
  have e1 : (s.at a).hostExec = s.hostExec := rfl
  have e2 : (s.at a).divCount = s.divCount := rfl
  simp only [e1, e2]
  by_cases hc : (s.hostExec || (en && decide (s.divCount = 0))) = true
  · simp only [clock, hc, ite_true] at h ⊢
    have ht := tick_at ha cfg smId view im sh s h
    simp only at ht
    rw [← ht]
    rfl
  · simp only [clock, hc] at h ⊢
    cases en with
    | false => rfl
    | true =>
        have hd : ¬ s.divCount = 0 := by
          intro h0; simp [h0] at hc
        simp only [Bool.false_eq_true, ite_false, ite_true, e2, hd]
        rfl

/-! ## The three machines in turn -/

/-- Element `i` of a list, or `d` past its end. -/
def nth {α : Type _} : List α → Nat → α → α
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: l, i + 1, d => nth l i d

/-- `nth` is `List.getD`, written so that the kernel gets through it quickly. -/
theorem nth_eq {α : Type _} (d : α) : ∀ (l : List α) (i : Nat), nth l i d = l.getD i d
  | [], _ => by simp [nth]
  | x :: l, 0 => by simp [nth]
  | x :: l, i + 1 => by simp [nth, nth_eq d l i]

/-- Looking up and applying a function can be done in either order. -/
theorem nth_map {α β : Type _} (f : α → β) (d : α) : ∀ (l : List α) (i : Nat),
    nth (l.map f) i (f d) = f (nth l i d)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => nth_map f d l i

/-- The program memory of `F`, decoded once for the whole run. -/
def program (F : ChipState) : List Instr := F.imem.toList.map decode

/-- Instruction `p` of a decoded program memory. -/
def fetch (prog : List Instr) (p : BitVec 5) : Instr := nth prog p.toNat (decode 0)

/-- Fetching from the decoded memory is fetching and then decoding. -/
theorem fetch_program (F : ChipState) : fetch (program F) = fun p => decode (F.imemFn p) := by
  funext p
  rw [fetch, program, nth_map, nth_eq]
  simp [ChipState.imemFn, List.getD_eq_getElem?_getD]

/-- Machine `i` of the chip. From 2 on it's machine 2. -/
def Chip.mach (c : Chip) (i : Nat) : Mach :=
  match c, i with
  | ⟨m0, _, _, _, _, _⟩, 0 => m0
  | ⟨_, m1, _, _, _, _⟩, 1 => m1
  | ⟨_, _, m2, _, _, _⟩, _ => m2

/-- The chip with another machine `i` and other pins. -/
def Chip.put (c : Chip) (i : Nat) (m : Mach) (sh : Pins) : Chip :=
  match c, i with
  | ⟨_, m1, m2, _, s1, s2⟩, 0 => ⟨m, m1, m2, sh, s1, s2⟩
  | ⟨m0, _, m2, _, s1, s2⟩, 1 => ⟨m0, m, m2, sh, s1, s2⟩
  | ⟨m0, m1, _, _, s1, s2⟩, _ => ⟨m0, m1, m, sh, s1, s2⟩

/-- One clock of machine `i` in every lane (`ChipState.stepSM`). -/
def Chip.clock (u : Nat) (F : ChipState) (prog : List Instr) (view : Nat) (i : Nat) (c : Chip) :
    Query × (Bool → Word → Chip) :=
  if (c.mach i).hostExec || F.enabled.getLsbD i then
    let r := Lanes.clock u (F.cfg i) (F.enabled.getLsbD i) i view (fetch prog) c.sh (c.mach i)
    (r.1, fun b w => (r.2 b w).1.norm fun m => (r.2 b w).2.norm fun sh => c.put i m sh)
  else (.none, fun _ _ => c)

section Correct

variable {n a : Nat}

/-- Putting a machine back where it was changes nothing. -/
theorem setSM_same (st : ChipState) (i : Nat) (hi : i < st.sms.size) : st.setSM i (st.sm i) = st := by
  have : st.sms.setIfInBounds i (st.sms.getD i {}) = st.sms := by
    apply Array.ext
    · simp
    · intro j h1 h2
      by_cases hj : i = j
      · subst hj; simp [Array.getD, hi]
      · exact Array.getElem_setIfInBounds_ne h2 hj
  simp only [ChipState.setSM, ChipState.sm, this]

/-- A machine that is off, and that the host hasn't asked for anything, does nothing. -/
theorem stepSM_off (st : ChipState) (view : Word) (i : Nat) (hi : i < st.sms.size)
    (h : ((st.sm i).hostExec || st.enabled.getLsbD i) = false) : st.stepSM view i = st := by
  simp only [Bool.or_eq_false_iff] at h
  have hs : ((st.sm i).hostExec || (st.enabled.getLsbD i && decide ((st.sm i).divCount = 0))) = false := by
    simp [h.1, h.2]
  simp only [ChipState.stepSM, hs, Bool.false_eq_true, ite_false]
  simp only [h.2, Bool.false_eq_true, ite_false]
  exact setSM_same st i hi

/-- **One clock of machine `i`.** In a lane that gives the answer, `Chip.clock` is
`ChipState.stepSM` of that lane's chip. -/
theorem Chip.clock_at (ha : a < n) (F : ChipState) (view : Nat) {i : Nat} (hi : i < 3) (c : Chip)
    {b : Bool} {w : Word} (h : (c.clock (ones n) F (program F) view i).1.Holds a b w) :
    ((c.clock (ones n) F (program F) view i).2 b w).at F a = (c.at F a).stepSM (get 32 view a) i := by
  obtain ⟨m0, m1, m2, sh, s1, s2⟩ := c
  by_cases hc : (((⟨m0, m1, m2, sh, s1, s2⟩ : Chip).mach i).hostExec || F.enabled.getLsbD i) = true
  · simp only [clock, hc, ite_true, fetch_program] at h ⊢
    have := Lanes.clock_at ha (F.cfg i) (F.enabled.getLsbD i) i view F.imemFn sh _ h
    simp only [Prod.mk.injEq] at this
    simp only [Mach.norm_eq, Pins.norm_eq]
    match i, hi with
    | 0, _ | 1, _ | 2, _ =>
      simp only [Chip.put, Chip.at, this.1, this.2]
      rfl
  · have hoff : ((((⟨m0, m1, m2, sh, s1, s2⟩ : Chip).at F a).sm i).hostExec ||
        ((⟨m0, m1, m2, sh, s1, s2⟩ : Chip).at F a).enabled.getLsbD i) = false := by
      have := Bool.eq_false_iff.mpr hc
      match i, hi with
      | 0, _ | 1, _ | 2, _ => exact this
    rw [stepSM_off _ _ i (by simp [Chip.at]; omega) hoff]
    simp only [clock, hc]
    rfl

end Correct

/-! ## Host operations -/

/-- What a host can write during a run: a word for a TX FIFO, or an instruction to execute. -/
inductive HostAct where
  | push (sm : Fin 3) (X : Nat)
  | exec (sm : Fin 3) (w : Word)

/-- What the host writes in lane `a`. -/
def HostAct.at (a : Nat) : HostAct → HostOp
  | .push sm X => .write (Reg.txf sm) (get 32 X a)
  | .exec sm w => .write (Reg.smInstr sm) w

/-- The chip after a host write. -/
def Chip.act (c : Chip) : Option HostAct → Chip
  | none => c
  | some (.push sm X) =>
      let m := c.mach sm
      if m.tx.length ≥ fifoDepth then c.put sm { m with txOver := true } c.sh
      else c.put sm { m with tx := m.tx ++ [X] } c.sh
  | some (.exec sm w) =>
      c.put sm { c.mach sm with execPending := some (w.extractLsb' 0 16), hostExec := true } c.sh

/-- In a lane, a host write does what `ChipState.hostWrite` does. -/
theorem Chip.act_at (F : ChipState) (c : Chip) (o : Option HostAct) (a : Nat) :
    (c.act o).at F a = (match o.map (HostAct.at a) with
      | some (.write r v) => (c.at F a).hostWrite r v
      | _ => c.at F a) := by
  obtain ⟨m0, m1, m2, sh, s1, s2⟩ := c
  match o with
  | none => rfl
  | some (.push sm X) =>
      have hf : ∀ m : Mach, (m.at a).tx.isFull = decide (m.tx.length ≥ fifoDepth) := by
        intro m; simp [Fifo.isFull, Mach.at]
      simp only [Option.map_some, HostAct.at, Chip.act]
      by_cases hc : ((⟨m0, m1, m2, sh, s1, s2⟩ : Chip).mach sm).tx.length ≥ fifoDepth
      · match sm with
        | 0 | 1 | 2 =>
          simp [Chip.mach] at hc
          simp [hc, Chip.mach, Chip.put, ChipState.hostWrite, Reg.txf, Reg.ctrl, Reg.fdebug, Reg.irq,
            Reg.irqForce, Reg.gpioOeInv, Reg.gpioOutInv, Reg.gpioInInv, Chip.at, ChipState.sm,
            ChipState.setSM, hf]
          simp [Mach.at]
      · match sm with
        | 0 | 1 | 2 =>
          simp [Chip.mach] at hc
          simp [show ¬ fifoDepth ≤ _ from Nat.not_le.mpr hc, Chip.mach, Chip.put, ChipState.hostWrite, Reg.txf,
            Reg.ctrl, Reg.fdebug, Reg.irq,
            Reg.irqForce, Reg.gpioOeInv, Reg.gpioOutInv, Reg.gpioInInv, Chip.at, ChipState.sm,
            ChipState.setSM, hf]
          simp [Mach.at, Fifo.push]
  | some (.exec sm w) =>
      match sm with
      | 0 | 1 | 2 =>
        simp only [Option.map_some, HostAct.at, Chip.act]
        simp [Chip.mach, Chip.put, ChipState.hostWrite, Reg.smInstr, Reg.smBase, Reg.ctrl, Reg.fdebug, Reg.irq,
          Reg.irqForce, Reg.gpioOeInv, Reg.gpioOutInv, Reg.gpioInInv, ChipState.smOfAddr, Chip.at,
          ChipState.sm, ChipState.setSM]
        simp [Mach.at]

/-- The synchronizer shifts. -/
def Chip.shift (c : Chip) (pads : Nat) : Chip :=
  match c with
  | ⟨m0, m1, m2, sh, s1, _⟩ => ⟨m0, m1, m2, sh, pads, s1⟩

/-- In a lane, the synchronizer shifts as in the model. -/
theorem Chip.shift_at (F : ChipState) (c : Chip) (P a : Nat) :
    (c.shift P).at F a = { c.at F a with sync2 := (c.at F a).sync1, sync1 := get 20 P a } := rfl

/-- `ChipState.step` with a host write or without a host is the machines one after the other, the
write, and the synchronizer. -/
theorem step_eq_clocks (st : ChipState) (pads : BitVec 20) (o : Option HostOp)
    (ho : ∀ r, o ≠ some (.read r)) :
    (st.step pads o).1 =
      (let run := ((st.stepSM st.pinsView 0).stepSM st.pinsView 1).stepSM st.pinsView 2
       let fin := match o with | some (.write r v) => run.hostWrite r v | _ => run
       { fin with sync2 := fin.sync1, sync1 := pads }) := by
  match o with
  | none => rfl
  | some (.write r v) => rfl
  | some (.read r) => exact absurd rfl (ho r)

/-! ## The lane numbers -/

/-- Every lane's own number in every lane, and `ones (2 ^ k)`, both made by doubling. With this, a
run over all pairs of bytes can get its bytes from the lane number. -/
def laneIds : Nat → Nat × Nat
  | 0 => (0, 1)
  | k + 1 =>
      force (laneIds k).1 fun X => force (laneIds k).2 fun u =>
      (X + 2 ^ (64 * 2 ^ k) * (2 ^ k * u + X), u + 2 ^ (64 * 2 ^ k) * u)

/-- Packing `m + n` values is packing `m` and then `n` behind them. -/
theorem pack_append (f : Nat → Nat) (m : Nat) : ∀ n, pack f (m + n) = pack f m + 2 ^ (64 * m) * pack (fun a => f (m + a)) n
  | 0 => by simp [pack]
  | n + 1 => by
      have e : 2 ^ (64 * (m + n)) = 2 ^ (64 * m) * 2 ^ (64 * n) := by rw [Nat.mul_add, Nat.pow_add]
      rw [← Nat.add_assoc, pack, pack_append f m n, pack, e, Nat.mul_add (2 ^ (64 * m)), Nat.mul_assoc]
      omega

/-- `laneIds k` is every number below `2 ^ k` in the lane with that number, and a one in each of
these lanes. -/
theorem laneIds_eq : ∀ k, laneIds k = (pack id (2 ^ k), ones (2 ^ k))
  | 0 => rfl
  | k + 1 => by
      have h : pack (fun a => 2 ^ k + a) (2 ^ k) = 2 ^ k * ones (2 ^ k) + pack id (2 ^ k) := by
        rw [ones, mul_pack, pack_add]; simp
      rw [laneIds, laneIds_eq k, force_eq, force_eq, Nat.pow_succ, Nat.mul_two, pack_append]
      simp only [id, h]
      rw [show ones (2 ^ k + 2 ^ k) = _ from pack_append (fun _ => 1) (2 ^ k) (2 ^ k)]
      rfl

/-- Bit `s` of lane `i` is bit `s` of the number `i`. -/
theorem testBit_ids {k i s : Nat} (hk : k ≤ 64) (hi : i < 2 ^ k) (hs : s < 64) :
    (pack id (2 ^ k)).testBit (64 * i + s) = i.testBit s := by
  have := testBit_pack (f := id) (n := 2 ^ k)
    (fun a ha => Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hk)) (a := i) hs
  rw [this]; simp [hi]

/-- Lane `i` has the word `i`. -/
theorem get_ids {k i : Nat} (hk : k ≤ 64) (hi : i < 2 ^ k) : get 32 (pack id (2 ^ k)) i = BitVec.ofNat 32 i := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [getLsbD_get, testBit_ids hk hi (by omega), BitVec.getLsbD_ofNat]

end Corollary.Lanes
