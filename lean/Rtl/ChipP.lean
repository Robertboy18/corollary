import Rtl.Boot
import Rtl.ChipN
import Rtl.ChipO
set_option linter.all false

/-!
# Host sessions with reads, writes and idle time

A host writes registers, reads results back, and waits in between. `session_run` is the theorem for
a session of these three in any order and number, with a device on the other pins. In every clock
the output pins are the model's, and in every read the host sees on MISO (bit 0 of `uo_out`, at the
rising edges of SCK) the word that the model returns.

What a program puts into its RX FIFO stays there until the host takes it, which is the last part of
this file. `pins_read` follows: a host that reads the FIFO gets the words that the machine has
received.
-/

namespace Rtl.Chip
open Corollary Corollary.Proofs

/-! ## MISO in the closed loop -/

/-- The level on MISO in one clock, which is `uo_out[0]` of the top module. -/
def misoOf (p : Pins) (f : Full) : BitVec 1 := (Top.out_uo_out (wires (extS p f.spi) f.chip).top f.chip.top).extractLsb' 0 1

/-- MISO comes straight from a register of the SPI port. -/
theorem misoOf_eq (p : Pins) (f : Full) : misoOf p f = f.spi.miso := by
  unfold misoOf
  rw [(outR_ports _ _).2.2]
  show ((outR f.chip).uoOut ++ f.spi.miso).extractLsb' 0 1 = f.spi.miso
  generalize (outR f.chip).uoOut = u; generalize f.spi.miso = v; bv_decide

/-- MISO on every clock of a closed loop: the host puts the waveform `hs` on its three SPI pins,
`env` sees the outputs of the chip and drives its other inputs, and the chip begins in `f`. -/
def misoF : List HostPins → Nat → Full → Env → List Bool
  | [], _, _, _ => []
  | h :: hs, k, f, env =>
      let p := env.pads k (outR f.chip)
      (misoOf (pinsWith h p.1) f == 1#1) :: misoF hs (k + 1) (fullStep (pinsWith h p.1) f) p.2

/-- MISO on every clock of the loop is what the SPI port by itself gives for the same inputs. -/
theorem misoF_eq : ∀ (hs : List HostPins) (k : Nat) (f : Full) (env : Env), misoF hs k f env = misoRun (loopIns hs k f env) f.spi
  | [], _, _, _ => rfl
  | h :: hs, k, f, env => by
      unfold misoF loopIns misoRun
      dsimp only
      rw [misoOf_eq, misoF_eq hs]; rfl

/-- **What the host sees during the waveform `hs`**: MISO in the clocks in which SCK rises. -/
def hostSees (hs : List HostPins) (k : Nat) (f : Full) (env : Env) : List Bool :=
  sampleAtRises (hs.map fun h => h.1 == 1#1) (misoF hs k f env)

/-- What the host sees during a waveform is what the SPI port by itself gives for the same inputs. -/
theorem hostSees_eq (hs : List HostPins) (k : Nat) (f : Full) (env : Env) : hostSees hs k f env = sampled (loopIns hs k f env) f.spi false := by
  unfold hostSees sampled sampleAtRises
  rw [misoF_eq]
  have : (hs.map fun h => h.1 == 1#1) = (loopIns hs k f env).map fun i => i.sck == 1#1 := by
    conv => lhs; rw [← loopIns_pins hs k f env]
    rw [List.map_map]; rfl
  rw [this]

/-! ## The loop, piece by piece -/

/-- The loop with two waveforms, one after the other, is the loop with the first and then the loop
with the second. -/
theorem loopF_append : ∀ (a b : List HostPins) (k : Nat) (f : Full) (env : Env),
    loopF (a ++ b) k f env = ((loopF a k f env).1 ++ (loopF b (k + a.length) (loopF a k f env).2.1 (loopF a k f env).2.2).1,
      (loopF b (k + a.length) (loopF a k f env).2.1 (loopF a k f env).2.2).2)
  | [], _, _, _, _ => rfl
  | h :: a, b, k, f, env => by
      show (_ :: (loopF (a ++ b) (k + 1) _ _).1, (loopF (a ++ b) (k + 1) _ _).2) = _
      rw [loopF_append a b]
      have : k + 1 + a.length = k + (h :: a).length := by simp only [List.length_cons]; omega
      rw [this]; rfl

/-- What the SPI port gets during two waveforms, one after the other, is what it gets during the
first and then during the second. -/
theorem loopIns_append : ∀ (a b : List HostPins) (k : Nat) (f : Full) (env : Env),
    loopIns (a ++ b) k f env = loopIns a k f env ++ loopIns b (k + a.length) (loopF a k f env).2.1 (loopF a k f env).2.2
  | [], _, _, _, _ => rfl
  | h :: a, b, k, f, env => by
      show _ :: loopIns (a ++ b) (k + 1) _ _ = _
      rw [loopIns_append a b]
      have : k + 1 + a.length = k + (h :: a).length := by simp only [List.length_cons]; omega
      rw [this]; rfl

/-- The SPI port at the end of the loop holds what it would hold after a run by itself, on the same
inputs. -/
theorem loop_spi : ∀ (hs : List HostPins) (k : Nat) (f : Full) (env : Env), (spiRun (loopIns hs k f env) f.spi).2 = (loopF hs k f env).2.1.spi
  | [], _, _, _ => rfl
  | h :: hs, k, f, env => loop_spi hs (k + 1) (fullStep (pinsWith h (env.pads k (outR f.chip)).1) f) (env.pads k (outR f.chip)).2

/-- The slot without a machine keeps its reset values. -/
theorem loop_slot3 : ∀ (hs : List HostPins) (k : Nat) (f : Full) (env : Env), Slot3 f.chip.top → Slot3 (loopF hs k f env).2.1.chip.top
  | [], _, _, _, h => h
  | _ :: hs, k, _, _, h => loop_slot3 hs (k + 1) _ _ (slot3_next _ _ h)

/-- The SPI port gives one entry for each clock, an operation or none. -/
theorem length_spiRun : ∀ (is : List Spi.In) (r : Spi.Regs), (spiRun is r).1.length = is.length
  | [], _ => rfl
  | i :: is, r => congrArg (· + 1) (length_spiRun is (Spi.next i r))

set_option maxRecDepth 10000 in
/-- A read frame has 326 clocks. -/
theorem length_readFrame (a : BitVec 7) : (readFrame a).length = 326 := rfl

/-! ## Sessions -/

/-- One thing that a host does: write a register, read one, or rest for `n` clocks. -/
inductive SpiAct where
  | write (a : BitVec 7) (v : Word)
  | read (a : BitVec 7)
  | rest (n : Nat)

/-- The waveform of an act on SCK, MOSI and CS_n. -/
def SpiAct.wave : SpiAct → List HostPins
  | .write a v => writeFrame a v
  | .read a => readFrame a
  | .rest n => List.replicate n (0, 0, 1)

/-- What the model gets in the clocks of an act. -/
def SpiAct.ops : SpiAct → List (Option HostOp)
  | .write a v => List.replicate 322 none ++ [some (.write a v)] ++ [none, none, none]
  | .read a => List.replicate 66 none ++ [some (.read a)] ++ List.replicate 259 none
  | .rest n => List.replicate n none

/-- The chip between two acts of the host: the registers hold the model's state, the SPI port is at
rest, and the slot without a machine has its reset values. -/
structure Between (f : Full) (st : ChipState) : Prop where
  holds : Holds f.chip st
  idle : Idle f.spi
  slot3 : Slot3 f.chip.top

/-- After a reset, the chip is between two acts of the host. -/
theorem between_reset : Between resetF {} := ⟨holds_reset, idle_reset, slot3_reset⟩

/-- Between two acts of the host, the SPI port asks for at most one operation. -/
theorem Between.one {f : Full} {st : ChipState} (h : Between f st) : OneOp f.spi := Or.inl h.idle.2.1

/-- While the host rests, the port stays at rest. -/
theorem rest_idle : ∀ (is : List Spi.In) (r : Spi.Regs), Idle r → (∀ i ∈ is, pinsOf i = (0, 0, 1)) → Idle (spiRun is r).2
  | [], _, h, _ => h
  | i :: is, r, h, hp => by
      obtain ⟨⟨m, hs⟩, r0, w0⟩ := h
      have hi := hp i (List.mem_cons_self ..)
      have s1 := (hs.step hi).to (s' := 0#2) (d' := 0#1) (c' := 3#2) (by decide) (by decide) rfl (by decide)
      have h1 := spi_off i _ (by rw [hs.cs]; decide)
      exact rest_idle is _ ⟨⟨_, s1⟩, h1.2.1, h1.2.2⟩ (fun j hj => hp j (List.mem_cons_of_mem _ hj))

/-- What the SPI port asks for during an act, and that it's at rest afterwards. -/
theorem act_spi (x : SpiAct) (r : Spi.Regs) (h : Idle r) (is : List Spi.In) (hp : is.map pinsOf = x.wave) :
    Idle (spiRun is r).2 ∧ (spiRun is r).1 = x.ops := by
  cases x with
  | write a v => exact frame_eq a v r h is hp
  | read a => exact ⟨(read_frame a r h is hp).1, (read_frame a r h is hp).2.1⟩
  | rest n =>
    have mb : ∀ i ∈ is, pinsOf i = (0, 0, 1) := by
      intro i hi
      have : pinsOf i ∈ is.map pinsOf := List.mem_map_of_mem hi
      rw [hp] at this
      exact (List.mem_replicate.mp this).2
    have lb : is.length = n := by have := congrArg List.length hp; simpa [SpiAct.wave] using this
    exact ⟨rest_idle is r h mb, by rw [rest_eq is r h mb, lb]; rfl⟩

/-- **One act of the host, in the loop**: the output pins, the registers and the device are the
model's. -/
theorem act_eq (x : SpiAct) (k : Nat) (f : Full) (st : ChipState) (env : Env) (h : Between f st) :
    (loopF x.wave k f env).1 = (runL x.ops k st env).1 ∧ Between (loopF x.wave k f env).2.1 (runL x.ops k st env).2.1 ∧
      (loopF x.wave k f env).2.2 = (runL x.ops k st env).2.2 := by
  obtain ⟨a1, a2⟩ := act_spi x f.spi h.idle _ (loopIns_pins x.wave k f env)
  have e := loop_eq x.wave k f st env h.holds h.one
  rw [a2] at e
  rw [loop_spi] at a1
  exact ⟨e.1, ⟨e.2.1, a1, loop_slot3 _ _ _ _ h.slot3⟩, e.2.2⟩

/-- **One read, in the loop**, of any register but GPIO_IN. At the forty rising edges of SCK in its
frame the host sees eight zeros and then, the most significant bit first, what the model's
`hostRead` returns in the 67th clock of the frame.

`Between f st` is what it starts from. A reset gives that (`between_reset`), and every write, read
and rest keeps it (`act_eq`). -/
theorem read_sees (a : BitVec 7) (ha : a ≠ Reg.gpioIn) (k : Nat) (f : Full) (st : ChipState) (env : Env) (h : Between f st) :
    hostSees (readFrame a) k f env =
      List.replicate 8 false ++ msbBits ((runL (List.replicate 66 none) k st env).2.1.hostRead a).1 := by
  obtain ⟨-, e2, i, e3, e4⟩ := read_frame a f.spi h.idle _ (loopIns_pins (readFrame a) k f env)
  rw [hostSees_eq, e4]
  -- the first 66 clocks, and the 67th
  obtain ⟨p, q, hs, hpq, hl⟩ : ∃ p q hs, readFrame a = p ++ q :: hs ∧ p.length = 66 := by
    have hlen : 66 < (readFrame a).length := by rw [length_readFrame]; omega
    refine ⟨(readFrame a).take 66, (readFrame a)[66], (readFrame a).drop 67, ?_, by rw [List.length_take]; omega⟩
    rw [List.getElem_cons_drop, List.take_append_drop]
  rw [hpq, loopIns_append] at e2 e3
  have l1 : (loopIns p k f env).length = 66 := by rw [← List.length_map (f := pinsOf), loopIns_pins, hl]
  generalize hf : (loopF p k f env).2.1 = f' at *
  generalize he : (loopF p k f env).2.2 = env' at *
  rw [List.getElem?_append_right (by omega), l1] at e3
  have e3 : spiIn (pinsWith q (env'.pads (k + p.length) (outR f'.chip)).1) f' = i := Option.some.inj e3
  rw [spiRun_append, loop_spi, hf] at e2
  have l2 : (spiRun (loopIns p k f env) f.spi).1.length = 66 := by rw [length_spiRun, l1]
  have e5 : (spiRun (loopIns p k f env) f.spi).1 = List.replicate 66 none := by
    have := congrArg (List.take 66) e2
    rw [List.take_left' l2] at this
    rw [this]; rfl
  have e6 : opOf f'.spi = some (.read a) := by
    have := congrArg (fun l => l[66]?) e2
    dsimp only at this
    rw [List.getElem?_append_right (by omega), l2] at this
    exact Option.some.inj this
  have e := loop_eq p k f st env h.holds h.one
  rw [e5, hf] at e
  have ea : f'.spi.addr = a := by
    unfold opOf at e6
    split at e6
    · exact absurd (Option.some.inj e6) (by simp)
    · split at e6
      · exact HostOp.read.inj (Option.some.inj e6)
      · exact absurd e6 (by simp)
  rw [← e3]
  congr 2
  exact read_eq f'.chip _ (wired_wires _ _) _ e.2.1 (hf ▸ loop_slot3 p k f env h.slot3) a ea ha

/-- The waveform of an act and its operations both have one entry for each clock. -/
theorem length_wave (x : SpiAct) : x.wave.length = x.ops.length := by
  have := congrArg List.length (act_spi x Spi.reset idle_reset _ (loopIns_pins x.wave 0 resetF (.stimulus []))).2
  rw [length_spiRun] at this
  rw [← this, ← List.length_map (f := pinsOf), loopIns_pins]

/-- What the host sees in the reads of a session: forty levels for each. -/
def seesF : List SpiAct → Nat → Full → Env → List (List Bool)
  | [], _, _, _ => []
  | x :: xs, k, f, env =>
      let r := loopF x.wave k f env
      let rest := seesF xs (k + x.wave.length) r.2.1 r.2.2
      match x with
      | .read _ => hostSees x.wave k f env :: rest
      | _ => rest

/-- What the model returns for the reads of the session `xs`, a word for each of them. The chip
looks up the register 66 clocks after the frame has begun. -/
def readsM : List SpiAct → Nat → ChipState → Env → List Word
  | [], _, _, _ => []
  | x :: xs, k, st, env =>
      let r := runL x.ops k st env
      let rest := readsM xs (k + x.ops.length) r.2.1 r.2.2
      match x with
      | .read a => ((runL (List.replicate 66 none) k st env).2.1.hostRead a).1 :: rest
      | _ => rest

/-- The levels on MISO for the word `v`: zeros during the command, then the word, the most
significant bit first. -/
def onMiso (v : Word) : List Bool := List.replicate 8 false ++ msbBits v

/-- `act_eq` and `read_sees` for a whole session, from any chip that is between two acts. -/
theorem acts_eq : ∀ (xs : List SpiAct) (k : Nat) (f : Full) (st : ChipState) (env : Env), Between f st →
    (∀ a, SpiAct.read a ∈ xs → a ≠ Reg.gpioIn) →
    (loopF (xs.flatMap SpiAct.wave) k f env).1 = (runL (xs.flatMap SpiAct.ops) k st env).1 ∧
    Between (loopF (xs.flatMap SpiAct.wave) k f env).2.1 (runL (xs.flatMap SpiAct.ops) k st env).2.1 ∧
    (loopF (xs.flatMap SpiAct.wave) k f env).2.2 = (runL (xs.flatMap SpiAct.ops) k st env).2.2 ∧
    seesF xs k f env = (readsM xs k st env).map onMiso
  | [], _, _, _, _, h, _ => ⟨rfl, h, rfl, rfl⟩
  | x :: xs, k, f, st, env, h, hx => by
      obtain ⟨a1, a2, a3⟩ := act_eq x k f st env h
      have ih := acts_eq xs (k + x.wave.length) _ _ (loopF x.wave k f env).2.2 a2 (fun a ha => hx a (List.mem_cons_of_mem _ ha))
      rw [List.flatMap_cons, List.flatMap_cons, loopF_append, runL_append, ← length_wave, ← a3]
      refine ⟨by rw [a1, ih.1], ih.2.1, ih.2.2.1, ?_⟩
      unfold seesF readsM
      dsimp only
      rw [← length_wave, ← a3, ih.2.2.2]
      cases x with
      | read a =>
        dsimp only
        rw [List.map_cons, show SpiAct.wave (.read a) = readFrame a from rfl,
          read_sees a (hx a (List.mem_cons_self ..)) k f st env h]; rfl
      | write a v => rfl
      | rest n => rfl

/-- **A host session with reads.** From reset the host does `xs`: register writes, register reads
and rests, in any order and number, the reads from any address but GPIO_IN. Meanwhile `env` sees the
output pins and drives the other inputs. In every clock the output pins are those of the model, and
in each read frame the host sees on MISO the word that the model's `hostRead` returns, after eight
zeros. -/
theorem session_run (xs : List SpiAct) (hx : ∀ a, SpiAct.read a ∈ xs → a ≠ Reg.gpioIn) (env : Env) :
    (loopF (xs.flatMap SpiAct.wave) 0 resetF env).1 = (runL (xs.flatMap SpiAct.ops) 0 {} env).1 ∧
    seesF xs 0 resetF env = (readsM xs 0 {} env).map onMiso :=
  let h := acts_eq xs 0 resetF {} env between_reset hx
  ⟨h.1, h.2.2.2⟩

/-! ## A word waits in the RX FIFO until the host reads it -/

/-- What is in the RX FIFO stays at its front. An instruction can only add a word behind it. -/
theorem execOp_rx (cfg : SMConfig) (k : Nat) (e : SMEnv) (sh : Shared) (s : SMState) (op : Op) :
    s.rx.data <+: (execOp cfg k e sh s op).s.rx.data := by
  have h0 : s.rx.data <+: s.rx.data := List.prefix_rfl
  have h1 : ∀ v, s.rx.data <+: (s.rx.push v).data := fun v => List.prefix_append _ _
  cases op with
  | jmp c a => cases c <;> exact h0
  | wait p src i =>
    cases src
    case irq => simp only [execOp, execWait]; repeat' split
                all_goals exact h0
    all_goals exact h0
  | in_ src c =>
    simp only [execOp, execIn]
    split
    · split
      · exact h0
      · exact h1 _
    · exact h0
  | out d c =>
    simp only [execOp, execOut]
    split
    · exact h0
    · cases d <;> exact h0
  | push i b _ =>
    simp only [execOp, execPush]; repeat' split
    all_goals first | exact h0 | exact h1 _
  | pull i b _ =>
    simp only [execOp, execPull]; repeat' split
    all_goals exact h0
  | mov d o src => cases d <;> exact h0
  | irq _ c w i =>
    simp only [execOp, execIrq]; repeat' split
    all_goals exact h0
  | set d v => cases d <;> exact h0

/-- What is in the RX FIFO stays at its front through an `if`, when it does so in both cases. -/
theorem ite_rx {c : Prop} [Decidable c] {p q : SMState × Shared} {l : List Word} (hp : l <+: p.1.rx.data) (hq : l <+: q.1.rx.data) :
    l <+: (if c then p else q).1.rx.data := by split <;> assumption

/-- What is in the RX FIFO stays at its front in an execution cycle. -/
theorem tick_rx (cfg : SMConfig) (k : Nat) (e : SMEnv) (sh : Shared) (s : SMState) : s.rx.data <+: (SM.tick cfg k e sh s).1.rx.data := by
  have h : ∀ (b : Bool) (op : Op), s.rx.data <+: (execOp cfg k e sh (if b then s else autopullRefill cfg s) op).s.rx.data := by
    intro b op
    have : (if b then s else autopullRefill cfg s).rx = s.rx := by
      cases b
      · show (autopullRefill cfg s).rx = s.rx
        unfold autopullRefill; split <;> rfl
      · rfl
    exact this ▸ execOp_rx cfg k e sh _ op
  unfold SM.tick
  refine ite_rx List.prefix_rfl ?_
  exact ite_rx (h _ _) (h _ _)

/-- Reading a machine after one of them has been replaced. -/
theorem sm_setSM (st : ChipState) (i j : Nat) (s : SMState) : (st.setSM i s).sm j = if i = j ∧ i < st.sms.size then s else st.sm j := by
  unfold ChipState.sm ChipState.setSM
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : i = j
  · subst h
    by_cases h2 : i < st.sms.size
    · simp [h2]
    · simp [h2]
  · simp [h]

/-- What is in the RX FIFO of machine `j` stays at its front while machine `i` does its part of a
clock. -/
theorem stepSM_rx (st : ChipState) (v : Word) (i j : Nat) : (st.sm j).rx.data <+: ((st.stepSM v i).sm j).rx.data := by
  unfold ChipState.stepSM
  dsimp only
  show _ <+: ((st.setSM i _).sm j).rx.data
  rw [sm_setSM]
  split
  · rename_i h; obtain ⟨rfl, -⟩ := h
    show _ <+: ((if _ then SM.tick _ _ _ _ _ else (_, _) : SMState × Shared).1).rx.data
    split
    · exact tick_rx _ _ _ _ _
    · exact List.prefix_rfl
  · exact List.prefix_rfl

/-- What is in the RX FIFO of machine `j` stays at its front while several machines do their part of
a clock. -/
theorem steps_rx (v : Word) (j : Nat) : ∀ (l : List Nat) (st : ChipState),
    (st.sm j).rx.data <+: ((l.foldl (fun st i => st.stepSM v i) st).sm j).rx.data
  | [], _ => List.prefix_rfl
  | i :: l, st => (stepSM_rx st v i j).trans (steps_rx v j l (st.stepSM v i))

/-- What is in the RX FIFO of machine `j` stays at its front in any number of clocks in which the
host does nothing. -/
theorem quiet_rx (j : Nat) : ∀ (n k : Nat) (st : ChipState) (env : Env),
    (st.sm j).rx.data <+: ((runL (List.replicate n none) k st env).2.1.sm j).rx.data
  | 0, _, _, _ => List.prefix_rfl
  | n + 1, k, st, env => (steps_rx _ j _ st).trans (quiet_rx j n (k + 1) (st.step (env.pads k st.outputs).1 none).1 (env.pads k st.outputs).2)

/-- What a read of an RX FIFO does: it takes out the first word and returns it, or returns 0 and
sets a flag if there's none. -/
theorem hostRead_rxf (st : ChipState) (j : Nat) (hj : j < 3) : st.hostRead (Reg.rxf j) =
    if (st.sm j).rx.isEmpty then (0, st.setSM j { st.sm j with rxUnder := true })
    else ((st.sm j).rx.peek, st.setSM j { st.sm j with rx := (st.sm j).rx.drop }) := by
  match j, hj with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

/-- A run is its first clock and then a run with the rest of the operations. -/
theorem runL_cons (op : Option HostOp) (ops : List (Option HostOp)) (k : Nat) (st : ChipState) (env : Env) :
    (runL (op :: ops) k st env).2 = (runL ops (k + 1) (st.step (env.pads k st.outputs).1 op).1 (env.pads k st.outputs).2).2 := rfl

/-- In the clock of a read, too, the machines only add words to the RX FIFOs. -/
theorem step_rx (st : ChipState) (v : BitVec 20) (a : BitVec 7) (j : Nat) :
    ((st.hostRead a).2.sm j).rx.data <+: ((st.step v (some (.read a))).1.sm j).rx.data := by
  unfold ChipState.step
  dsimp only
  generalize st.hostRead a = p
  obtain ⟨w, s⟩ := p
  exact steps_rx s.pinsView j (List.range numSM) s

/-- A read frame for the RX FIFO of machine `j` returns its first word and leaves the others. -/
theorem pop_rx (j : Nat) (hj : j < 3) (k : Nat) (st : ChipState) (env : Env) (w : Word) (l : List Word) (h : w :: l <+: (st.sm j).rx.data) :
    ((runL (List.replicate 66 none) k st env).2.1.hostRead (Reg.rxf j)).1 = w ∧
      l <+: ((runL (SpiAct.read (Reg.rxf j)).ops k st env).2.1.sm j).rx.data := by
  have q := h.trans (quiet_rx j 66 k st env)
  have e : (SpiAct.read (Reg.rxf j)).ops = List.replicate 66 none ++ some (.read (Reg.rxf j)) :: List.replicate 259 none :=
    List.append_assoc ..
  rw [e, runL_append]
  dsimp only
  generalize (runL (List.replicate 66 none) k st env).2.1 = s1 at *
  generalize (runL (List.replicate 66 none) k st env).2.2 = e1 at *
  generalize k + (List.replicate 66 (none : Option HostOp)).length = k1
  obtain ⟨t, ht⟩ := q
  have he : (s1.sm j).rx.isEmpty = false := by unfold Fifo.isEmpty; rw [← ht]; rfl
  have hz : j < s1.sms.size := by
    refine Decidable.byContradiction fun hn => ?_
    have : s1.sm j = {} := by unfold ChipState.sm; simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (Nat.le_of_not_lt hn)]
    rw [this] at he; exact absurd he (by decide)
  have r := hostRead_rxf s1 j hj
  rw [he] at r
  have r1 : s1.hostRead (Reg.rxf j) = ((s1.sm j).rx.peek, s1.setSM j { s1.sm j with rx := (s1.sm j).rx.drop }) := r
  refine ⟨by rw [r1]; show (s1.sm j).rx.data.headD 0 = w; rw [← ht]; rfl, ?_⟩
  rw [runL_cons]
  refine List.IsPrefix.trans ?_ (quiet_rx j 259 _ _ _)
  refine List.IsPrefix.trans ?_ (step_rx s1 _ _ j)
  rw [r1]
  show l <+: ((s1.setSM j _).sm j).rx.data
  rw [sm_setSM, if_pos ⟨rfl, hz⟩]
  show l <+: (s1.sm j).rx.data.tail
  rw [← ht]
  exact List.prefix_append l t

/-- If the words `l` are at the front of the RX FIFO of machine `j`, one read for each of them
returns them all, in order. -/
theorem reads_rx (j : Nat) (hj : j < 3) : ∀ (l : List Word) (k : Nat) (st : ChipState) (env : Env), l <+: (st.sm j).rx.data →
    readsM (List.replicate l.length (.read (Reg.rxf j))) k st env = l
  | [], _, _, _, _ => rfl
  | w :: l, k, st, env, h => by
      obtain ⟨p1, p2⟩ := pop_rx j hj k st env w l h
      show _ :: readsM (List.replicate l.length (.read (Reg.rxf j))) _ _ _ = _
      rw [p1, reads_rx j hj l _ _ _ p2]

/-- The session of a host that writes `ws`, rests for `n` clocks and then reads register `a` `j`
times. -/
def readBack (ws : List (BitVec 7 × Word)) (n : Nat) (a : BitVec 7) (j : Nat) : List SpiAct :=
  ws.map (fun w => .write w.1 w.2) ++ .rest n :: List.replicate j (.read a)

/-- All reads of the session `readBack ws n a j` are of register `a`. -/
theorem mem_readBack {ws : List (BitVec 7 × Word)} {n j : Nat} {a a' : BitVec 7} (h : SpiAct.read a' ∈ readBack ws n a j) : a' = a := by
  unfold readBack at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨w, -, hw⟩ := List.mem_map.mp h; exact absurd hw (by simp)
  · rcases List.mem_cons.mp h with h | h
    · exact absurd h (by simp)
    · exact SpiAct.read.inj (List.mem_replicate.mp h).2

/-- Writes at the start of a session return no words. -/
theorem readsM_writes : ∀ (ws : List (BitVec 7 × Word)) (xs : List SpiAct) (k : Nat) (st : ChipState) (env : Env),
    readsM (ws.map (fun w => .write w.1 w.2) ++ xs) k st env =
      readsM xs (k + (sessionOps ws).length) (runL (sessionOps ws) k st env).2.1 (runL (sessionOps ws) k st env).2.2
  | [], _, _, _, _ => rfl
  | w :: ws, xs, k, st, env => by
      have e : sessionOps (w :: ws) = (SpiAct.write w.1 w.2).ops ++ sessionOps ws := rfl
      rw [e, runL_append, List.length_append, ← Nat.add_assoc]
      exact readsM_writes ws xs _ _ _

section
-- the terms below hold whole sessions, and the elaborator must not evaluate one
attribute [local irreducible] runL ChipState.hostRead

/-- A rest at the start of a session returns no words. -/
theorem readsM_rest (n : Nat) (xs : List SpiAct) (k : Nat) (st : ChipState) (env : Env) :
    readsM (.rest n :: xs) k st env = readsM xs (k + (List.replicate n (none : Option HostOp)).length)
      (runL (List.replicate n none) k st env).2.1 (runL (List.replicate n none) k st env).2.2 := rfl

/-- One read returns one word. -/
theorem readsM_read (a : BitVec 7) (k : Nat) (st : ChipState) (env : Env) :
    readsM [.read a] k st env = [((runL (List.replicate 66 none) k st env).2.1.hostRead a).1] := rfl

/-- What the model returns for one read after a session: `hostRead` of the chip 66 clocks after the
rest. -/
theorem reads_once (ws : List (BitVec 7 × Word)) (n : Nat) (a : BitVec 7) (env : Env) :
    readsM (readBack ws n a 1) 0 {} env = [((runL (List.replicate (n + 66) none) (0 + (sessionOps ws).length)
      (runL (sessionOps ws) 0 {} env).2.1 (runL (sessionOps ws) 0 {} env).2.2).2.1.hostRead a).1] := by
  unfold readBack
  rw [readsM_writes, List.replicate_one, readsM_rest, readsM_read]
  have e : List.replicate (n + 66) (none : Option HostOp) = List.replicate n none ++ List.replicate 66 none :=
    List.replicate_append_replicate.symm
  rw [e, runL_append]

end

/-- **A host reads back what a machine received.**

Say that the RX FIFO of machine `j` begins with the words `l` once the host has written `ws` from
reset and `n` clocks have passed. The theorems on the receiving programs say so. Then a host that
rests any number `m` of clocks longer and reads that FIFO once per word sees the words of `l` on
MISO, in order. In each read frame that is eight zeros and then the word, the most significant bit
first, at the forty rising edges of SCK. -/
theorem pins_read (ws : List (BitVec 7 × Word)) (n : Nat) (env : Env) (j : Nat) (hj : j < 3) (l : List Word)
    (h : l <+: rxOfR (onPins ws n env).2.1.chip j) (m : Nat) :
    seesF (readBack ws (n + m) (Reg.rxf j) l.length) 0 resetF env = l.map onMiso := by
  have ne : ∀ j < 3, Reg.rxf j ≠ Reg.gpioIn := by decide
  rw [(session_run (readBack ws (n + m) (Reg.rxf j) l.length) (fun a ha => mem_readBack ha ▸ ne j hj) env).2]
  congr 1
  unfold readBack
  rw [readsM_writes]
  rw [(onPins_eq ws n env).2.1 j] at h
  unfold onModel at h
  rw [runL_append] at h
  refine reads_rx j hj l _ _ _ ?_
  show l <+: ((runL (List.replicate (n + m) none) _ _ _).2.1.sm j).rx.data
  rw [← List.replicate_append_replicate, runL_append]
  exact h.trans (quiet_rx j m _ _ _)

end Rtl.Chip
