import Corollary.Proofs.Uart

/-!
# Continuous UART transmission

`Corollary.Proofs.Uart` runs one transaction from reset at one divider. `uart_tx_stream` is about
runs of any length at every divider. Take any clock divider `d` from 1 to 65535, any first byte, any
number of further bytes and any host that writes them in time. Then the TX pin of the whole chip
model has

  `8 d + 1` idle cycles, the frames of the bytes one after the other, `8 d` cycles per bit and no
  gap, and then idle for as long as you look.

*Where it starts* (`uartTxAt d b`): the host has loaded the transmitter (the image of `uartTx 1`),
switched it on, written `d` to its clock divider register and the first byte `b` to its TX FIFO. For
`d = 1` and `d = 3` this is `uartTxStart d b`, where `uart_tx_frame_div1` and `uart_tx_frame_div3`
start (`uartTxStart_eq_at`). Lean's kernel can run the loader for a given divider but not for an
unknown `d`, which is why the start is written with a register write.

*The host* follows a schedule: in cycle `c` it writes the byte `h c`, if there is one, to the TX
FIFO, and it does nothing else (`runHost`, which is `runOps` with the schedule as a function of the
cycle, see `runOps_eq`). It doesn't look at the chip, so `runFeed`, which writes when the FIFO has
room, is not a case of this. In time means: before cycle `80 d i`, in which the transmitter pulls
byte `i`, the host has written at least `i` bytes and at most `i + 3`. So byte `i` is there when
it's pulled, and the FIFO with its four places is never written while it's full. After the last pull
the host writes nothing.

`uart_tx_frame` is the case without further bytes for `d = 1` and `d = 3`, and `uart_tx_frame_div1`
and `uart_tx_frame_div3` are the two dividers with 16 idle cycles at the end. `uart_tx_paced` gives
one host that is always in time, for every list of bytes: it writes one byte per frame.

Four things are left out: a wait before the first byte or between bytes (the machine then waits at
its `pull` with the line high, and nothing here says that it goes on correctly), a host that fills
the FIFO too far or reacts to the chip, a divider register of 0, and the receiver.

## How it is proved

1. *Execution cycles*, for all programs and configurations. `tick_setTx`, `tick_pull`: a cycle that
   waits for a delay, or executes `jmp`, `out`, `set` or `mov` (not from `status`) with autopull
   off, neither reads nor writes the TX FIFO, and a `pull` without `ifempty` reads only the first
   word. `tick_pins`: a cycle that waits for a delay or executes `jmp` (not on a pin), `out`, `set`,
   `pull` or `mov` (not from the pins) doesn't read the pins. `tick_clkdiv`: a cycle doesn't depend
   on the clock divider.
2. *The chip with one machine switched on* (`UartTx.St`), for any configuration and program memory.
   `cyc_chip`, `cyc_chip_write`: one clock of `ChipState.step` is `St.next`, a step of that machine
   and of the synchronizer. `scan_ticks`, `scanPull_ticks`: if a run of execution cycles touches
   neither the FIFO nor the pins, then at any divider it's the same run with each cycle lasting
   `div` clocks.
3. *A certificate* (`UartTx.Cert`), a few facts about the transmitter program with no divider in
   them, which Lean's kernel checks for all 256 bytes. There are three states in which the machine
   gets to its `pull`: after loading, after a frame that ended in a 0, and after one that ended in a
   1. From each of them, with byte `b` first in the FIFO, the machine is in a state `mid b` nine
   execution cycles later, which only depends on `b`. 71 cycles after that it's back at the `pull`,
   in the state for the last bit of `b`. In between no cycle touched the FIFO or read a pin, and TX
   was high for eight cycles and then had the start bit and the eight data bits. With the FIFO empty
   the `pull` waits with the line high. Checking this takes the kernel about one minute and 1 GB.
4. `feed_stream`, for any machine with such a fact about one byte: induction on the number of bytes.

The theorems depend on `propext`, `Classical.choice` and `Quot.sound` only.
-/

namespace Corollary

/-! ## The TX FIFO in one execution cycle -/

/-- The machine `s` with `f` in the place of its TX FIFO. -/
def SMState.setTx (s : SMState) (f : Fifo) : SMState := { s with tx := f }

/-- Operations that neither read nor write the TX FIFO when autopull is off. `wait`, `in`, `push`
and `irq` don't either, but no proof here needs them, so they are left out. -/
def Op.txBlind : Op → Bool
  | .jmp .. | .out .. | .set .. => true
  | .mov _ _ src => src != .status
  | _ => false

/-- With autopull off, a `txBlind` operation does the same whatever is in the TX FIFO, and leaves it
as it is. -/
theorem execOp_setTx (cfg : SMConfig) (i : Nat) (env : SMEnv) (sh : Shared) (s : SMState)
    (f : Fifo) (op : Op) (hop : op.txBlind = true) (hap : cfg.shift.autopull = false) :
    execOp cfg i env sh (s.setTx f) op =
      { execOp cfg i env sh s op with s := (execOp cfg i env sh s op).s.setTx f } := by
  cases op with
  | jmp c a => cases c <;> rfl
  | out dst n =>
      simp only [execOp, execOut, hap, SMState.setTx]
      cases dst <;> simp <;> rfl
  | mov dst o src =>
      have : movSource cfg env (s.setTx f) src = movSource cfg env s src := by
        cases src <;> first | rfl | simp [Op.txBlind] at hop
      simp only [execOp, execMov, this]
      cases dst <;> rfl
  | set dst data => cases dst <;> rfl
  | _ => simp [Op.txBlind] at hop

/-- This execution cycle doesn't touch the TX FIFO: the machine waits for a delay, or autopull is
off and the instruction is `txBlind`. -/
def SMState.txBlind (cfg : SMConfig) (env : SMEnv) (s : SMState) : Bool :=
  (decide (s.delay > 0) && !s.hostExec) ||
    (!cfg.shift.autopull && (decode (s.currentWord env)).op.txBlind)

/-- A `txBlind` execution cycle does the same whatever is in the TX FIFO, and leaves it as it is,
for all programs and configurations. -/
theorem tick_setTx (cfg : SMConfig) (i : Nat) (env : SMEnv) (sh : Shared) (s : SMState) (f : Fifo)
    (h : s.txBlind cfg env = true) :
    SM.tick cfg i env sh (s.setTx f) =
      ((SM.tick cfg i env sh s).1.setTx f, (SM.tick cfg i env sh s).2) := by
  by_cases hd : s.delay > 0 ∧ ¬ s.hostExec
  · simp [SM.tick, SMState.setTx, hd]
  · have hd' : ¬ ((s.setTx f).delay > 0 ∧ ¬ (s.setTx f).hostExec) := hd
    have hb : cfg.shift.autopull = false ∧ (decode (s.currentWord env)).op.txBlind = true := by
      simp [SMState.txBlind] at h
      rcases h with h | h
      · exact absurd ⟨h.1, by simp [h.2]⟩ hd
      · exact h
    have hw : (s.setTx f).currentWord env = s.currentWord env := rfl
    have hr1 : autopullRefill cfg (s.setTx f) = s.setTx f := by simp [autopullRefill, hb.1]
    have hr2 : autopullRefill cfg s = s := by simp [autopullRefill, hb.1]
    simp only [SM.tick, hd, hd', ite_false, hw, hr1, hr2, ite_self]
    rw [execOp_setTx cfg i env sh s f _ hb.2 hb.1]
    by_cases hs : (execOp cfg i env sh s (decode (s.currentWord env)).op).stalled = true
    · simp [hs, SMState.setTx]
    · simp [hs, SMState.setTx]
      exact ⟨rfl, rfl⟩

/-- This execution cycle executes a `pull` without `ifempty`, with autopull off. -/
def SMState.pulls (cfg : SMConfig) (env : SMEnv) (s : SMState) : Bool :=
  match (decode (s.currentWord env)).op with
  | .pull false _ _ => !cfg.shift.autopull && !(decide (s.delay > 0) && !s.hostExec)
  | _ => false

/-- A `pull` without `ifempty` on a TX FIFO with `w :: ws` does what it does on `[w]`, and leaves
`ws`, for all programs and configurations. -/
theorem tick_pull (cfg : SMConfig) (i : Nat) (env : SMEnv) (sh : Shared) (s : SMState) (w : Word)
    (ws : List Word) (h : s.pulls cfg env = true) :
    SM.tick cfg i env sh (s.setTx ⟨w :: ws⟩) =
      ((SM.tick cfg i env sh (s.setTx ⟨[w]⟩)).1.setTx ⟨ws⟩,
        (SM.tick cfg i env sh (s.setTx ⟨[w]⟩)).2) := by
  unfold SMState.pulls at h
  split at h
  next blk low heq =>
    have hap : cfg.shift.autopull = false := by
      cases hc : cfg.shift.autopull <;> simp [hc] at h ⊢
    have hd : ¬ (s.delay > 0 ∧ ¬ s.hostExec) := by
      intro hd
      simp [hap, hd.1, hd.2] at h
    have hd' : ∀ f, ¬ ((s.setTx f).delay > 0 ∧ ¬ (s.setTx f).hostExec) := fun _ => hd
    have hw : ∀ f, (s.setTx f).currentWord env = s.currentWord env := fun _ => rfl
    simp only [SM.tick, hd', ite_false, hw, heq, execOp, execPull]
    simp [hap, Fifo.isEmpty, Fifo.peek, Fifo.drop, SMState.setTx]
  next => simp at h

/-! ## Pins and the clock divider in one execution cycle -/

/-- Operations that don't read the pins. -/
def Op.pinsBlind : Op → Bool
  | .jmp c _ => c != .pin
  | .out .. | .set .. | .pull .. => true
  | .mov _ _ src => src != .pins
  | _ => false

/-- A `pinsBlind` operation does the same whatever is on the pins. -/
theorem execOp_pins (cfg : SMConfig) (i : Nat) (env : SMEnv) (sh : Shared) (s : SMState)
    (v : Word) (op : Op) (hop : op.pinsBlind = true) :
    execOp cfg i { env with pinsIn := v } sh s op = execOp cfg i env sh s op := by
  cases op with
  | jmp c a => cases c <;> first | rfl | simp [Op.pinsBlind] at hop
  | out dst n => rfl
  | set dst data => rfl
  | pull a b low => rfl
  | mov dst o src => cases src <;> first | rfl | simp [Op.pinsBlind] at hop
  | _ => simp [Op.pinsBlind] at hop

/-- This execution cycle doesn't read the pins: the machine waits for a delay, or the instruction is
`pinsBlind`. -/
def SMState.pinsBlind (env : SMEnv) (s : SMState) : Bool :=
  (decide (s.delay > 0) && !s.hostExec) || (decode (s.currentWord env)).op.pinsBlind

/-- A `pinsBlind` execution cycle does the same whatever is on the pins, for all programs and
configurations. -/
theorem tick_pins (cfg : SMConfig) (i : Nat) (env : SMEnv) (sh : Shared) (s : SMState) (v : Word)
    (h : s.pinsBlind env = true) :
    SM.tick cfg i { env with pinsIn := v } sh s = SM.tick cfg i env sh s := by
  by_cases hd : s.delay > 0 ∧ ¬ s.hostExec
  · simp [SM.tick, hd]
  · have hb : (decode (s.currentWord env)).op.pinsBlind = true := by
      simp [SMState.pinsBlind] at h
      rcases h with h | h
      · exact absurd ⟨h.1, by simp [h.2]⟩ hd
      · exact h
    have hw : s.currentWord { env with pinsIn := v } = s.currentWord env := rfl
    simp only [SM.tick, hd, ite_false, hw, fun s' => execOp_pins cfg i env sh s' v _ hb]

/-- The settings `c` with `v` in the register of the clock divider. -/
abbrev SMConfig.withClkdiv (c : SMConfig) (v : BitVec 16) : SMConfig := { c with clkdiv := v }

/-- An execution cycle doesn't depend on the clock divider, for all programs and configurations. -/
theorem tick_clkdiv (c : SMConfig) (v : BitVec 16) (i : Nat) (env : SMEnv) (sh : Shared)
    (s : SMState) : SM.tick (c.withClkdiv v) i env sh s = SM.tick c i env sh s := rfl

/-- A machine never divides by zero. -/
theorem SMConfig.div_pos (c : SMConfig) : 0 < c.div := by
  unfold SMConfig.div
  split
  · exact Nat.one_pos
  · next h =>
      rcases Nat.eq_zero_or_pos c.clkdiv.toNat with h0 | h0
      · exact absurd (BitVec.eq_of_toNat_eq h0) h
      · exact h0

/-- With `d` in the divider register, for `d` from 1 to 65535, the machine divides by `d`. -/
theorem SMConfig.div_ofNat (c : SMConfig) {d : Nat} (hd : 0 < d) (hd' : d < 65536) :
    (c.withClkdiv (BitVec.ofNat 16 d)).div = d := by
  have ht : (BitVec.ofNat 16 d).toNat = d := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hd'
  have hne : BitVec.ofNat 16 d ≠ 0 := fun h0 => by
    have := congrArg BitVec.toNat h0
    rw [ht] at this
    simp at this
    omega
  show (if BitVec.ofNat 16 d = 0 then 1 else (BitVec.ofNat 16 d).toNat) = d
  split
  · next h0 => exact absurd h0 hne
  · exact ht

/-- Setting a counter to zero that is zero already changes nothing. -/
theorem SMState.divCount_eta (s : SMState) (h : s.divCount = 0) : { s with divCount := 0 } = s := by
  cases s; simp_all

namespace Proofs

open Programs

-- The certificate compares the loaded chip with a state that is written out, so there has to be a
-- way to decide whether two chip states are equal.
deriving instance DecidableEq for ChipState

/-! ## A run with a host schedule -/

/-- What the chip puts out at the start of each of `n` cycles, with the host doing `host c`, if
anything, in cycle `c`. This is `runOps` with the schedule as a function of the cycle (`runOps_eq`),
and `runCollect` if the host does nothing (`runCollect_eq`). -/
def runHostAux (host : Nat → Option HostOp) : Nat → Nat → ChipState → Env → List ChipOut
  | 0, _, _, _ => []
  | n + 1, cycle, st, env =>
      let o := st.outputs
      let (pads, env') := env.pads cycle o
      o :: runHostAux host n (cycle + 1) (st.step pads (host cycle)).1 env'

@[inherit_doc runHostAux]
def runHost (st : ChipState) (host : Nat → Option HostOp) (env : Env) (n : Nat) : List ChipOut :=
  runHostAux host n 0 st env

/-- The loops of `runCollect` and `runHost` do the same if the host does nothing. -/
theorem runCollectAux_eq (n cycle : Nat) (st : ChipState) (env : Env) (outs : Array ChipOut) :
    (runCollectAux n cycle st env outs).1 =
      outs.toList ++ runHostAux (fun _ => none) n cycle st env := by
  induction n generalizing cycle st env outs with
  | zero => simp [runCollectAux, runHostAux]
  | succ n ih => simp [runCollectAux, runHostAux, ih]

/-- `runCollect` is `runHost` with a host that does nothing. -/
theorem runCollect_eq (st : ChipState) (env : Env) (n : Nat) :
    (runCollect st env n).1 = runHost st (fun _ => none) env n := by
  simp [runCollect, runHost, runCollectAux_eq]

/-- The loops of `runOps` and `runHost` do the same if the schedule is looked up in the list. -/
theorem runOpsAux_eq (n cycle : Nat) (ops : List (Nat × HostOp)) (st : ChipState) (env : Env)
    (outs : Array ChipOut) :
    (runOpsAux n cycle ops st env outs).1 =
      outs.toList ++ runHostAux (fun c => (ops.find? (·.1 = c)).map (·.2)) n cycle st env := by
  induction n generalizing cycle st env outs with
  | zero => simp [runOpsAux, runHostAux]
  | succ n ih => simp [runOpsAux, runHostAux, ih]

/-- `runOps` is `runHost` with the host's action in cycle `c` looked up in the list. -/
theorem runOps_eq (st : ChipState) (env : Env) (n : Nat) (ops : List (Nat × HostOp)) :
    (runOps st env n ops).1 = runHost st (fun c => (ops.find? (·.1 = c)).map (·.2)) env n := by
  simp [runOps, runHost, runOpsAux_eq]

namespace UartTx

/-- Nothing is connected to the pads. They are high unless the chip drives them. -/
def idleEnv : Env := constEnv (BitVec.allOnes 20)

/-- The levels at the pads in `idleEnv`, which don't depend on the cycle. -/
def idlePads (o : ChipOut) : BitVec 20 := (idleEnv.pads 0 o).1

/-- `idleEnv` has these levels in every cycle and never changes. -/
theorem idleEnv_pads (cycle : Nat) (o : ChipOut) :
    idleEnv.pads cycle o = (idlePads o, idleEnv) := by
  simp [idlePads, idleEnv, constEnv, Env.pads]

/-- One clock with nothing connected to the pads. -/
def cyc (st : ChipState) (op : Option HostOp) : ChipState := (st.step (idlePads st.outputs) op).1

/-- The level of the TX pin. -/
def txLevel (o : ChipOut) : Bool := o.uioOut.getLsbD uartTxPin

/-- The host writes the byte `b` to the transmitter's TX FIFO. -/
def txWrite (b : BitVec 8) : HostOp := .write (Reg.txf uartTxSm) (b.setWidth 32)

/-- The levels of TX at the start of cycles `1 .. n`, and the chip after `n` cycles with nothing
connected to the pads. In cycle `c` the host writes the byte `h c`, if there is one, to the TX FIFO. -/
def feed (h : Nat → Option (BitVec 8)) : Nat → ChipState → List Bool × ChipState
  | 0, st => ([], st)
  | n + 1, st =>
      let st' := cyc st ((h 0).map txWrite)
      let r := feed (fun c => h (c + 1)) n st'
      (txLevel st'.outputs :: r.1, r.2)

/-- A run of `a + b` cycles is a run of `a` and then one of `b`. -/
theorem feed_add (h : Nat → Option (BitVec 8)) (a b : Nat) (st : ChipState) :
    feed h (a + b) st =
      ((feed h a st).1 ++ (feed (fun c => h (c + a)) b (feed h a st).2).1,
        (feed (fun c => h (c + a)) b (feed h a st).2).2) := by
  induction a generalizing h st with
  | zero => simp [feed]
  | succ a ih =>
      rw [Nat.succ_add]
      simp only [feed, ih, List.cons_append]
      rfl

/-- The TX pin in the loop of `runHost` is what `feed` computes. -/
theorem pinTrace_runHostAux (h : Nat → Option (BitVec 8)) (n cycle : Nat) (st : ChipState) :
    pinTrace (runHostAux (fun c => (h c).map txWrite) (n + 1) cycle st idleEnv) uartTxPin =
      txLevel st.outputs :: (feed (fun c => h (c + cycle)) n st).1 := by
  induction n generalizing cycle st with
  | zero => simp [runHostAux, pinTrace, feed, txLevel, uartTxPin]
  | succ n ih =>
      rw [runHostAux]
      simp only [idleEnv_pads]
      have hs : (fun c => h (c + 1 + cycle)) = fun c => h (c + (cycle + 1)) := by
        funext c; congr 1; omega
      have := ih (cycle + 1) (cyc st ((h cycle).map txWrite))
      simp only [pinTrace, List.map_cons] at this ⊢
      simp only [feed, Nat.zero_add, hs, cyc] at this ⊢
      rw [this]
      simp [txLevel, uartTxPin]

/-- The levels of the TX pin in a run with nothing connected, as `feed` computes them. -/
theorem pinTrace_runHost (h : Nat → Option (BitVec 8)) (n : Nat) (st : ChipState) :
    pinTrace (runHost st (fun c => (h c).map txWrite) idleEnv (n + 1)) uartTxPin =
      txLevel st.outputs :: (feed h n st).1 :=
  pinTrace_runHostAux h n 0 st

/-- The bytes that the host writes in cycles `0 .. n - 1`, in order. -/
def sent (h : Nat → Option (BitVec 8)) : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 => (h 0).toList ++ sent (fun c => h (c + 1)) n

/-- What is written in `a + b` cycles is what is written in the first `a` and then in the next `b`. -/
theorem sent_add (h : Nat → Option (BitVec 8)) (a b : Nat) :
    sent h (a + b) = sent h a ++ sent (fun c => h (c + a)) b := by
  induction a generalizing h with
  | zero => simp [sent]
  | succ a ih =>
      rw [Nat.succ_add]
      simp only [sent, ih, List.append_assoc]
      rfl

/-- A host that writes nothing has sent nothing. -/
theorem sent_none (n : Nat) : sent (fun _ => none) n = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sent, ih]

/-! ## The chip with one enabled machine -/

/-- A chip in which only machine 0 is loaded and switched on and no pin is inverted: that machine,
the shared pins and interrupt flags, and the two registers of the synchronizer. -/
structure St where
  s : SMState
  sh : Shared
  sync1 : BitVec 20
  sync2 : BitVec 20
  deriving DecidableEq

namespace St

/-- The whole chip in state `q`, with the settings `cfg` for machine 0 and the program memory `im`. -/
def chip (cfg : SMConfig) (im : Array (BitVec 16)) (q : St) : ChipState :=
  { sms := #[q.s, {}, {}], cfgs := #[cfg, {}, {}], imem := im, enabled := 1, shared := q.sh,
    sync1 := q.sync1, sync2 := q.sync2 }

/-- What machine 0 sees apart from the shared state. -/
def env (cfg : SMConfig) (im : Array (BitVec 16)) (q : St) : SMEnv :=
  { pinsIn := (q.chip cfg im).pinsView, imem := (q.chip cfg im).imemFn }

/-- Machine 0 executes in this clock. -/
def ticks (q : St) : Bool := q.s.hostExec || decide (q.s.divCount = 0)

/-- Machine 0's part of one clock: it executes if its divider has come around, and the divider
counts. -/
def exec (cfg : SMConfig) (im : Array (BitVec 16)) (q : St) : St :=
  let r := if q.ticks then SM.tick cfg 0 (q.env cfg im) q.sh q.s else (q.s, q.sh)
  { q with s := { r.1 with divCount := if r.1.divCount = 0 then cfg.div - 1 else r.1.divCount - 1 }
           sh := r.2 }

/-- One clock with nothing connected to the pads and no host: machine 0's part, and then the
synchronizer shifts. -/
def next (cfg : SMConfig) (im : Array (BitVec 16)) (q : St) : St :=
  { q.exec cfg im with sync1 := idlePads (q.chip cfg im).outputs, sync2 := q.sync1 }

/-- The host writes `w` to machine 0's TX FIFO. -/
def push (w : Word) (q : St) : St :=
  { q with s := if q.s.tx.isFull then { q.s with txOver := true }
                else { q.s with tx := q.s.tx.push w } }

/-- The state `q` with the words `ws` in the TX FIFO. -/
def setTx (q : St) (ws : List Word) : St := { q with s := q.s.setTx ⟨ws⟩ }

/-- The state `q` with the bytes `bs` in the TX FIFO, as the host writes them. -/
def fed (q : St) (bs : List (BitVec 8)) : St := q.setTx (bs.map (·.setWidth 32))

/-- The level of the TX pin. -/
def lvl (q : St) : Bool := txLevel ({ shared := q.sh } : ChipState).outputs

/-- This clock doesn't touch the TX FIFO. -/
def quiet (cfg : SMConfig) (im : Array (BitVec 16)) (q : St) : Bool :=
  !q.ticks || q.s.txBlind cfg (q.env cfg im)

/-- This clock executes a `pull` without `ifempty`. -/
def pulls (cfg : SMConfig) (im : Array (BitVec 16)) (q : St) : Bool :=
  q.ticks && q.s.pulls cfg (q.env cfg im)

end St

/-- The machines' part of one clock: every machine in turn, before the host's write and the
synchronizer. -/
def machines (st : ChipState) : ChipState :=
  (List.range numSM).foldl (fun s i => s.stepSM st.pinsView i) st

/-- A clock without a host is the machines' part and then the synchronizer. -/
theorem step_none (st : ChipState) (pads : BitVec 20) :
    (st.step pads none).1 = { machines st with sync2 := (machines st).sync1, sync1 := pads } := rfl

/-- A clock with a host write is the machines' part, the write, and then the synchronizer. -/
theorem step_write (st : ChipState) (pads : BitVec 20) (a : BitVec 7) (v : Word) :
    (st.step pads (some (.write a v))).1 =
      { (machines st).hostWrite a v with
        sync2 := ((machines st).hostWrite a v).sync1, sync1 := pads } := rfl

/-- With one machine switched on, the machines' part of a clock is `St.exec`. -/
theorem machines_chip (cfg : SMConfig) (im : Array (BitVec 16)) (q : St) :
    machines (q.chip cfg im) = (q.exec cfg im).chip cfg im := by
  simp [machines, ChipState.stepSM, St.chip, St.exec, St.env, St.ticks, ChipState.sm,
    ChipState.cfg, ChipState.setSM, numSM, List.range, List.range.loop]

/-- One clock of the whole chip is `St.next`. -/
theorem cyc_chip (cfg : SMConfig) (im : Array (BitVec 16)) (q : St) :
    cyc (q.chip cfg im) none = (q.next cfg im).chip cfg im := by
  rw [cyc, step_none, machines_chip]
  rfl

/-- A host write to machine 0's TX FIFO is `St.push`. -/
theorem hostWrite_chip (cfg : SMConfig) (im : Array (BitVec 16)) (q : St) (w : Word) :
    (q.chip cfg im).hostWrite (Reg.txf uartTxSm) w = (q.push w).chip cfg im := by
  by_cases hf : q.s.tx.isFull = true <;>
    simp [ChipState.hostWrite, Reg.txf, uartTxSm, Reg.ctrl, Reg.fdebug, Reg.irq, Reg.irqForce,
      Reg.gpioOeInv, Reg.gpioOutInv, Reg.gpioInInv, St.chip, St.push, ChipState.sm,
      ChipState.setSM, hf]

/-- One clock of the whole chip with a host write to machine 0's TX FIFO is `St.next` and then
`St.push`. -/
theorem cyc_chip_write (cfg : SMConfig) (im : Array (BitVec 16)) (q : St) (b : BitVec 8) :
    cyc (q.chip cfg im) (some (txWrite b)) =
      ((q.next cfg im).push (b.setWidth 32)).chip cfg im := by
  rw [cyc, txWrite, step_write, machines_chip, hostWrite_chip]
  rfl

/-- The level of the TX pin only depends on the shared state. -/
theorem outputs_chip (cfg : SMConfig) (im : Array (BitVec 16)) (q : St) :
    txLevel (q.chip cfg im).outputs = q.lvl := rfl

namespace St

/-- In a quiet clock the machine does the same whatever is in the TX FIFO, and leaves it as it is. -/
theorem exec_setTx {cfg : SMConfig} {im : Array (BitVec 16)} {q : St}
    (hq : q.quiet cfg im = true) (ws : List Word) :
    (q.setTx ws).exec cfg im = (q.exec cfg im).setTx ws := by
  have he : (q.setTx ws).env cfg im = q.env cfg im := rfl
  have ht : (q.setTx ws).ticks = q.ticks := rfl
  simp only [exec, he, ht]
  cases hc : q.ticks with
  | false => rfl
  | true =>
      have hb : q.s.txBlind cfg (q.env cfg im) = true := by simpa [quiet, hc] using hq
      have hs : (q.setTx ws).s = q.s.setTx ⟨ws⟩ := rfl
      have hsh : (q.setTx ws).sh = q.sh := rfl
      simp only [hs, hsh, ite_true, tick_setTx cfg 0 (q.env cfg im) q.sh q.s ⟨ws⟩ hb]
      rfl

/-- A quiet clock, with the shift of the synchronizer, does the same whatever is in the TX FIFO, and
leaves it as it is. -/
theorem next_setTx {cfg : SMConfig} {im : Array (BitVec 16)} {q : St}
    (hq : q.quiet cfg im = true) (ws : List Word) :
    (q.setTx ws).next cfg im = (q.next cfg im).setTx ws := by
  simp only [next, exec_setTx hq]
  rfl

/-- If the clock pulls, the machine takes the first word and leaves the others. -/
theorem exec_pull {cfg : SMConfig} {im : Array (BitVec 16)} {q : St}
    (hp : q.pulls cfg im = true) (w : Word) (ws : List Word) :
    (q.setTx (w :: ws)).exec cfg im = ((q.setTx [w]).exec cfg im).setTx ws := by
  have he : ∀ ws, (q.setTx ws).env cfg im = q.env cfg im := fun _ => rfl
  have ht : ∀ ws, (q.setTx ws).ticks = q.ticks := fun _ => rfl
  have hs : ∀ ws, (q.setTx ws).s = q.s.setTx ⟨ws⟩ := fun _ => rfl
  have hsh : ∀ ws, (q.setTx ws).sh = q.sh := fun _ => rfl
  simp only [pulls, Bool.and_eq_true] at hp
  simp only [exec, he, ht, hs, hsh, hp.1, ite_true,
    tick_pull cfg 0 (q.env cfg im) q.sh q.s w ws hp.2]
  rfl

/-- A clock that pulls, with the shift of the synchronizer, takes the first word from the TX FIFO
and leaves the others. -/
theorem next_pull {cfg : SMConfig} {im : Array (BitVec 16)} {q : St}
    (hp : q.pulls cfg im = true) (w : Word) (ws : List Word) :
    (q.setTx (w :: ws)).next cfg im = ((q.setTx [w]).next cfg im).setTx ws := by
  simp only [next]
  rw [exec_pull hp w ws]
  rfl

/-- A write lands at the back of the TX FIFO if there is room. -/
theorem push_setTx (q : St) (ws : List Word) (w : Word) (h : ws.length < 4) :
    (q.setTx ws).push w = q.setTx (ws ++ [w]) := by
  have : ¬ 4 ≤ ws.length := by omega
  simp [push, setTx, SMState.setTx, Fifo.isFull, Fifo.push, fifoDepth, this]

/-- A byte written to an empty TX FIFO is the only one in it. -/
theorem push_fed_nil (q : St) (b : BitVec 8) :
    (q.setTx []).push (b.setWidth 32) = (q.setTx []).fed [b] := by
  rw [push_setTx q [] _ (by decide)]
  rfl

/-- The level of TX doesn't depend on the TX FIFO. -/
theorem lvl_fed (q : St) (bs : List (BitVec 8)) : (q.fed bs).lvl = q.lvl := rfl

/-- A clock that doesn't touch the TX FIFO, with or without a host write: the byte lands at the back
of the FIFO. -/
theorem cyc_quiet {cfg : SMConfig} {im : Array (BitVec 16)} {q : St} (hq : q.quiet cfg im = true)
    (bs : List (BitVec 8)) (o : Option (BitVec 8)) (hroom : (bs ++ o.toList).length ≤ 4) :
    cyc ((q.fed bs).chip cfg im) (o.map txWrite) =
      ((q.next cfg im).fed (bs ++ o.toList)).chip cfg im := by
  cases o with
  | none =>
      show cyc ((q.setTx _).chip cfg im) none = _
      rw [cyc_chip, next_setTx hq]
      simp [fed]
  | some b =>
      have hl : (bs.map (·.setWidth 32) : List Word).length < 4 := by
        rw [List.length_map]
        simp only [Option.toList_some, List.length_append, List.length_cons, List.length_nil]
          at hroom
        omega
      show cyc ((q.setTx _).chip cfg im) (some (txWrite b)) = _
      rw [cyc_chip_write, next_setTx hq, push_setTx _ _ _ hl]
      simp [fed]

/-- A clock that pulls the first byte of the TX FIFO, with or without a host write. -/
theorem cyc_pull {cfg : SMConfig} {im : Array (BitVec 16)} {q : St} (hp : q.pulls cfg im = true)
    (b : BitVec 8) (bs : List (BitVec 8)) (o : Option (BitVec 8))
    (hroom : (bs ++ o.toList).length ≤ 4) :
    cyc ((q.fed (b :: bs)).chip cfg im) (o.map txWrite) =
      (((q.setTx [b.setWidth 32]).next cfg im).fed (bs ++ o.toList)).chip cfg im := by
  cases o with
  | none =>
      show cyc ((q.setTx (b.setWidth 32 :: bs.map (·.setWidth 32))).chip cfg im) none = _
      rw [cyc_chip, next_pull hp]
      simp [fed]
  | some c =>
      have hl : (bs.map (·.setWidth 32) : List Word).length < 4 := by
        rw [List.length_map]
        simp only [Option.toList_some, List.length_append, List.length_cons, List.length_nil]
          at hroom
        omega
      show cyc ((q.setTx (b.setWidth 32 :: bs.map (·.setWidth 32))).chip cfg im)
        (some (txWrite c)) = _
      rw [cyc_chip_write, next_pull hp, push_setTx _ _ _ hl]
      simp [fed]

end St

/-! ## Execution cycles and core clocks -/

/-- The machine and the shared state: a chip state without the synchronizer. -/
structure Core where
  s : SMState
  sh : Shared
  deriving DecidableEq

/-- What machine 0 sees when it doesn't read pins. -/
def blankEnv (im : Array (BitVec 16)) : SMEnv := { pinsIn := 0, imem := fun a => im.getD a.toNat 0 }

namespace Core

/-- One execution cycle. -/
def tick (cfg : SMConfig) (im : Array (BitVec 16)) (c : Core) : Core :=
  ⟨(SM.tick cfg 0 (blankEnv im) c.sh c.s).1, (SM.tick cfg 0 (blankEnv im) c.sh c.s).2⟩

/-- The machine executes in the next clock. -/
def ready (c : Core) : Bool := !c.s.hostExec && decide (c.s.divCount = 0)

/-- Level of the UART TX pin. -/
def lvl (c : Core) : Bool := txLevel ({ shared := c.sh } : ChipState).outputs

/-- The state `c` with the words `ws` in the TX FIFO. -/
def setTx (c : Core) (ws : List Word) : Core := { c with s := c.s.setTx ⟨ws⟩ }

/-- The execution cycle touches neither the TX FIFO nor the pins. -/
def blind (cfg : SMConfig) (im : Array (BitVec 16)) (c : Core) : Bool :=
  c.s.txBlind cfg (blankEnv im) && c.s.pinsBlind (blankEnv im)

/-- The execution cycle is a `pull` without `ifempty` that reads no pin. -/
def pulls (cfg : SMConfig) (im : Array (BitVec 16)) (c : Core) : Bool :=
  c.s.pulls cfg (blankEnv im) && c.s.pinsBlind (blankEnv im)

end Core

namespace St

/-- The state without the synchronizer. -/
def core (q : St) : Core := ⟨q.s, q.sh⟩

/-- A clock in which the machine doesn't execute: only the divider counts. -/
theorem next_wait {cfg : SMConfig} {im : Array (BitVec 16)} {q : St} (h1 : q.s.hostExec = false)
    (h2 : q.s.divCount ≠ 0) :
    q.quiet cfg im = true ∧
      (q.next cfg im).core = ⟨{ q.s with divCount := q.s.divCount - 1 }, q.sh⟩ := by
  constructor
  · simp [quiet, ticks, h1, h2]
  · simp [next, exec, ticks, core, h1, h2]

/-- A clock in which the machine executes without reading pins, at any clock divider: it does the
execution cycle of `Core.tick`, and the divider starts again. -/
theorem next_tick {cfg : SMConfig} {im : Array (BitVec 16)} {q : St} (v : BitVec 16)
    (hr : q.core.ready = true) (hb : q.s.pinsBlind (blankEnv im) = true) :
    (q.next (cfg.withClkdiv v) im).core =
      ⟨{ (q.core.tick cfg im).s with
          divCount := if (q.core.tick cfg im).s.divCount = 0 then (cfg.withClkdiv v).div - 1
                      else (q.core.tick cfg im).s.divCount - 1 },
        (q.core.tick cfg im).sh⟩ := by
  have ht : q.ticks = true := by
    simp only [Core.ready, core, Bool.and_eq_true] at hr
    simp [ticks, of_decide_eq_true hr.2]
  have he : q.env (cfg.withClkdiv v) im =
      { blankEnv im with pinsIn := (q.chip (cfg.withClkdiv v) im).pinsView } := rfl
  simp only [next, exec, ht, ite_true, he, tick_clkdiv, tick_pins cfg 0 (blankEnv im) q.sh q.s _ hb]
  rfl

/-- Whether a clock is quiet doesn't depend on the clock divider. -/
theorem quiet_withClkdiv (cfg : SMConfig) (im : Array (BitVec 16)) (q : St) (v : BitVec 16) :
    q.quiet (cfg.withClkdiv v) im = (!q.ticks || q.s.txBlind cfg (blankEnv im)) := rfl

/-- Whether a clock pulls doesn't depend on the clock divider. -/
theorem pulls_withClkdiv (cfg : SMConfig) (im : Array (BitVec 16)) (q : St) (v : BitVec 16) :
    q.pulls (cfg.withClkdiv v) im = (q.ticks && q.s.pulls cfg (blankEnv im)) := rfl

end St

/-! ## Runs of the machine -/

section Runs

variable (cfg : SMConfig) (im : Array (BitVec 16))

/-- The levels of TX after each of `k` clocks that don't touch the TX FIFO, and the state after
them, or `none` if one of the clocks isn't `quiet`. -/
def scan : Nat → St → Option (List Bool × St)
  | 0, q => some ([], q)
  | k + 1, q =>
      if q.quiet cfg im then
        let q' := q.next cfg im
        (scan k q').map fun r => (q'.lvl :: r.1, r.2)
      else none

/-- A `pull` of the byte `b` and then `k` clocks that don't touch the TX FIFO: the levels of TX
after each of the `k + 1` clocks, and the state after them. -/
def scanPull (k : Nat) (p : St) (b : BitVec 8) : Option (List Bool × St) :=
  if p.pulls cfg im then
    let q := (p.setTx [b.setWidth 32]).next cfg im
    (scan cfg im k q).map fun r => (q.lvl :: r.1, r.2)
  else none

/-- The levels of TX after each of `k` execution cycles that touch neither the TX FIFO nor the pins,
and the state after them. It's `none` if one of them does, or if the machine isn't ready to execute
before each cycle and at the end. -/
def scanT : Nat → Core → Option (List Bool × Core)
  | 0, c => if c.ready then some ([], c) else none
  | k + 1, c =>
      if c.ready && c.blind cfg im then
        let c' := c.tick cfg im
        (scanT k c').map fun r => (c'.lvl :: r.1, r.2)
      else none

/-- A `pull` of the byte `b` followed by `k` such execution cycles. -/
def scanPullT (k : Nat) (p : Core) (b : BitVec 8) : Option (List Bool × Core) :=
  if p.ready && p.pulls cfg im then
    let c := (p.setTx [b.setWidth 32]).tick cfg im
    (scanT cfg im k c).map fun r => (c.lvl :: r.1, r.2)
  else none

variable {cfg im}

/-- While the machine leaves the TX FIFO alone, the chip's TX levels are those of `scan`, and what
the host writes queues up behind what is in the FIFO. -/
theorem feed_scan {k : Nat} {q e : St} {lv : List Bool} (hs : scan cfg im k q = some (lv, e))
    (bs : List (BitVec 8)) (h : Nat → Option (BitVec 8)) (hroom : (bs ++ sent h k).length ≤ 4) :
    feed h k ((q.fed bs).chip cfg im) = (lv, (e.fed (bs ++ sent h k)).chip cfg im) := by
  induction k generalizing q lv bs h with
  | zero =>
      simp only [scan, Option.some.injEq, Prod.mk.injEq] at hs
      simp [feed, sent, ← hs.1, ← hs.2]
  | succ k ih =>
      simp only [scan] at hs
      split at hs
      next hq =>
        cases hk : scan cfg im k (q.next cfg im) with
        | none => simp [hk] at hs
        | some r =>
            obtain ⟨lv', e'⟩ := r
            simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
            obtain ⟨rfl, rfl⟩ := hs
            have hroom' : ((bs ++ (h 0).toList) ++ sent (fun c => h (c + 1)) k).length ≤ 4 := by
              simpa [sent, List.append_assoc] using hroom
            have h1 : (bs ++ (h 0).toList).length ≤ 4 := by
              simp only [List.length_append] at hroom' ⊢; omega
            simp only [feed, St.cyc_quiet hq bs (h 0) h1, outputs_chip, ih hk _ _ hroom']
            simp [sent, St.fed, St.lvl, St.setTx, List.append_assoc]
      next => simp at hs

/-- The chip through a `pull` and the clocks after it is what `scanPull` computes. -/
theorem feed_scanPull {k : Nat} {p e : St} {b : BitVec 8} {lv : List Bool}
    (hs : scanPull cfg im k p b = some (lv, e)) (bs : List (BitVec 8))
    (h : Nat → Option (BitVec 8)) (hroom : (bs ++ sent h (k + 1)).length ≤ 4) :
    feed h (k + 1) ((p.fed (b :: bs)).chip cfg im) =
      (lv, (e.fed (bs ++ sent h (k + 1))).chip cfg im) := by
  simp only [scanPull] at hs
  split at hs
  next hp =>
    cases hk : scan cfg im k ((p.setTx [b.setWidth 32]).next cfg im) with
    | none => simp [hk] at hs
    | some r =>
        obtain ⟨lv', e'⟩ := r
        simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        have hroom' : ((bs ++ (h 0).toList) ++ sent (fun c => h (c + 1)) k).length ≤ 4 := by
          simpa [sent, List.append_assoc] using hroom
        have h1 : (bs ++ (h 0).toList).length ≤ 4 := by
          simp only [List.length_append] at hroom' ⊢; omega
        simp only [feed, St.cyc_pull hp b bs (h 0) h1, outputs_chip, feed_scan hk _ _ hroom']
        simp [sent, St.fed, St.lvl, St.setTx, List.append_assoc]
  next => simp at hs

/-- A scan of `a` cycles and then one of `b` cycles, from where the first one ended, are a scan of
`a + b` cycles. -/
theorem scan_add {a b : Nat} {q e1 e2 : St} {l1 l2 : List Bool}
    (h1 : scan cfg im a q = some (l1, e1)) (h2 : scan cfg im b e1 = some (l2, e2)) :
    scan cfg im (a + b) q = some (l1 ++ l2, e2) := by
  induction a generalizing q l1 with
  | zero =>
      simp only [scan, Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      simpa using h2
  | succ a ih =>
      rw [Nat.succ_add]
      simp only [scan] at h1 ⊢
      split at h1
      next hq =>
        cases hk : scan cfg im a (q.next cfg im) with
        | none => simp [hk] at h1
        | some r =>
            obtain ⟨l, e⟩ := r
            simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
            obtain ⟨rfl, rfl⟩ := h1
            simp [hq, ih hk]
      next => simp at h1

/-- Clocks in which the machine waits for its divider: the level stays, and the divider counts down
to zero. -/
theorem scan_wait : ∀ (j : Nat) (q : St), q.s.hostExec = false → q.s.divCount = j →
    ∃ e, scan cfg im j q = some (List.replicate j q.lvl, e) ∧
      e.core = ⟨{ q.s with divCount := 0 }, q.sh⟩ := by
  intro j
  induction j with
  | zero =>
      intro q _ h2
      exact ⟨q, rfl, by simp [St.core, SMState.divCount_eta _ h2]⟩
  | succ j ih =>
      intro q h1 h2
      obtain ⟨hq, hn⟩ := St.next_wait (cfg := cfg) (im := im) h1 (by omega)
      have hs : (q.next cfg im).s = { q.s with divCount := q.s.divCount - 1 } := congrArg Core.s hn
      have hsh : (q.next cfg im).sh = q.sh := congrArg Core.sh hn
      obtain ⟨e, he, hc⟩ := ih (q.next cfg im) (by rw [hs]; exact h1) (by rw [hs]; simp; omega)
      have hl : (q.next cfg im).lvl = q.lvl := by simp [St.lvl, hsh]
      refine ⟨e, ?_, ?_⟩
      · simp [scan, hq, he, hl, List.replicate_succ]
      · rw [hc]; simp [hs, hsh]

/-- If `scanT` succeeds, the machine was ready to execute at the start. -/
theorem scanT_ready {k : Nat} {c : Core} {r : List Bool × Core} (h : scanT cfg im k c = some r) :
    c.ready = true := by
  cases k with
  | zero =>
      simp only [scanT] at h
      split at h
      next hr => exact hr
      next => simp at h
  | succ k =>
      simp only [scanT] at h
      split at h
      next hr => simp only [Bool.and_eq_true] at hr; exact hr.1
      next => simp at h

/-- What it means to be ready: no instruction from the host is waiting, and the divider is at zero. -/
theorem Core.ready_iff {c : Core} (h : c.ready = true) :
    c.s.hostExec = false ∧ c.s.divCount = 0 := by
  simp only [Core.ready, Bool.and_eq_true] at h
  exact ⟨by simpa using h.1, of_decide_eq_true h.2⟩

/-- One execution cycle is `div` clocks, at any clock divider. The machine executes in the first one
and waits in the others, and the level is the one after the execution cycle. -/
theorem scan_tick (v : BitVec 16) {q : St} (hr : q.core.ready = true)
    (hb : q.core.blind cfg im = true) (hr' : (q.core.tick cfg im).ready = true) :
    ∃ e, scan (cfg.withClkdiv v) im (cfg.withClkdiv v).div q =
        some (List.replicate (cfg.withClkdiv v).div (q.core.tick cfg im).lvl, e) ∧
      e.core = q.core.tick cfg im := by
  obtain ⟨j, hj⟩ : ∃ j, (cfg.withClkdiv v).div = j + 1 :=
    ⟨(cfg.withClkdiv v).div - 1, by have := SMConfig.div_pos (cfg.withClkdiv v); omega⟩
  simp only [Core.blind, Bool.and_eq_true] at hb
  have hq : q.quiet (cfg.withClkdiv v) im = true := by
    rw [St.quiet_withClkdiv]
    simp [show q.s.txBlind cfg (blankEnv im) = true from hb.1]
  obtain ⟨hhe, hdc⟩ := Core.ready_iff hr'
  have hn := St.next_tick (cfg := cfg) (im := im) v hr hb.2
  rw [hdc, hj] at hn
  simp only [ite_true, Nat.add_sub_cancel] at hn
  have hs : (q.next (cfg.withClkdiv v) im).s = { (q.core.tick cfg im).s with divCount := j } :=
    congrArg Core.s hn
  have hsh : (q.next (cfg.withClkdiv v) im).sh = (q.core.tick cfg im).sh := congrArg Core.sh hn
  obtain ⟨e, he, hc⟩ := scan_wait (cfg := cfg.withClkdiv v) (im := im) j
    (q.next (cfg.withClkdiv v) im) (by rw [hs]; exact hhe) (by rw [hs])
  have hl : (q.next (cfg.withClkdiv v) im).lvl = (q.core.tick cfg im).lvl := by
    simp [St.lvl, Core.lvl, hsh]
  refine ⟨e, ?_, ?_⟩
  · rw [hj]
    simp [scan, hq, he, hl, List.replicate_succ]
  · rw [hc, hs, hsh]
    have := SMState.divCount_eta _ hdc
    simp only [this]

/-- Execution cycles as clocks, at any clock divider: `k` execution cycles are `div * k` clocks from
any state with the same machine and shared state, and each level is held for `div` clocks. -/
theorem scan_ticks (v : BitVec 16) : ∀ (k : Nat) (c c2 : Core) (lv : List Bool),
    scanT cfg im k c = some (lv, c2) → ∀ q : St, q.core = c →
    ∃ e, scan (cfg.withClkdiv v) im ((cfg.withClkdiv v).div * k) q =
        some (lv.flatMap (List.replicate (cfg.withClkdiv v).div), e) ∧ e.core = c2 := by
  intro k
  induction k with
  | zero =>
      intro c c2 lv h q hq
      simp only [scanT] at h
      split at h
      next =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨q, by simp [scan], hq⟩
      next => simp at h
  | succ k ih =>
      intro c c2 lv h q hq
      simp only [scanT] at h
      split at h
      next hrb =>
        cases hk : scanT cfg im k (c.tick cfg im) with
        | none => simp [hk] at h
        | some r =>
            obtain ⟨lv', c3⟩ := r
            simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hr' := scanT_ready hk
            simp only [Bool.and_eq_true] at hrb
            subst hq
            obtain ⟨e1, he1, hc1⟩ := scan_tick v hrb.1 hrb.2 hr'
            obtain ⟨e, he, hc⟩ := ih _ _ _ hk e1 hc1
            refine ⟨e, ?_, hc⟩
            rw [Nat.mul_succ, Nat.add_comm, scan_add he1 he]
            simp
      next => simp at h

/-- A `pull` and the execution cycles after it as clocks, at any clock divider: `k + 1` execution
cycles are `div * (k + 1)` clocks from any state with the same machine and shared state, and each
level is held for `div` clocks. -/
theorem scanPull_ticks (v : BitVec 16) {k : Nat} {p c2 : Core} {lv : List Bool} {b : BitVec 8}
    (h : scanPullT cfg im k p b = some (lv, c2)) (q : St) (hq : q.core = p) :
    ∃ e, scanPull (cfg.withClkdiv v) im ((cfg.withClkdiv v).div * (k + 1) - 1) q b =
        some (lv.flatMap (List.replicate (cfg.withClkdiv v).div), e) ∧ e.core = c2 := by
  obtain ⟨j, hj⟩ : ∃ j, (cfg.withClkdiv v).div = j + 1 :=
    ⟨(cfg.withClkdiv v).div - 1, by have := SMConfig.div_pos (cfg.withClkdiv v); omega⟩
  subst hq
  simp only [scanPullT] at h
  split at h
  next hrp =>
    simp only [Bool.and_eq_true, Core.pulls] at hrp
    obtain ⟨hr, hpull, hpins⟩ := hrp
    cases hk : scanT cfg im k ((q.core.setTx [b.setWidth 32]).tick cfg im) with
    | none => simp [hk] at h
    | some r =>
        obtain ⟨lv', c3⟩ := r
        simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hhe, hdc⟩ := Core.ready_iff (scanT_ready hk)
        have ht : q.ticks = true := by
          simp [St.ticks, show q.s.divCount = 0 from (Core.ready_iff hr).2]
        have hp : q.pulls (cfg.withClkdiv v) im = true := by
          rw [St.pulls_withClkdiv]
          simp [ht, show q.s.pulls cfg (blankEnv im) = true from hpull]
        have hn := St.next_tick (cfg := cfg) (im := im) (q := q.setTx [b.setWidth 32]) v hr hpins
        have hcore : (q.setTx [b.setWidth 32]).core = q.core.setTx [b.setWidth 32] := rfl
        rw [hcore, hdc, hj] at hn
        simp only [ite_true, Nat.add_sub_cancel] at hn
        have hs : ((q.setTx [b.setWidth 32]).next (cfg.withClkdiv v) im).s =
            { ((q.core.setTx [b.setWidth 32]).tick cfg im).s with divCount := j } :=
          congrArg Core.s hn
        have hsh : ((q.setTx [b.setWidth 32]).next (cfg.withClkdiv v) im).sh =
            ((q.core.setTx [b.setWidth 32]).tick cfg im).sh := congrArg Core.sh hn
        obtain ⟨e1, he1, hc1⟩ := scan_wait (cfg := cfg.withClkdiv v) (im := im) j
          ((q.setTx [b.setWidth 32]).next (cfg.withClkdiv v) im) (by rw [hs]; exact hhe)
          (by rw [hs])
        have hc1' : e1.core = (q.core.setTx [b.setWidth 32]).tick cfg im := by
          rw [hc1, hs, hsh]
          have := SMState.divCount_eta _ hdc
          simp only [this]
        obtain ⟨e, he, hc⟩ := scan_ticks v k _ _ _ hk e1 hc1'
        have hl : ((q.setTx [b.setWidth 32]).next (cfg.withClkdiv v) im).lvl =
            ((q.core.setTx [b.setWidth 32]).tick cfg im).lvl := by
          simp [St.lvl, Core.lvl, hsh]
        refine ⟨e, ?_, hc⟩
        have hK : (cfg.withClkdiv v).div * (k + 1) - 1 = j + (cfg.withClkdiv v).div * k := by
          rw [Nat.mul_succ, hj]; omega
        rw [hK]
        simp only [scanPull, hp, ite_true, scan_add he1 he, Option.map_some, hl]
        rw [hj]
        simp [List.replicate_succ]
  next => simp at h

end Runs

/-! ## Streams -/

/-- **From one byte to any number of bytes**, whatever the machine. Suppose that from any state `P`
in which the machine pulls, each byte is sent in `L` cycles and the machine ends in a state `Q`
(`hbyte`), that `Q` states are `P` states (`hQ`), and that from a `Q` state the line stays high once
the FIFO is empty (`hidle`). Then the bytes `bs` are sent back to back, `L` cycles
each, with the levels `segf b` while `b` is sent. The host has to be in time: `r` bytes follow `b`,
counting the ones that are in the FIFO already. Before cycle `L i` at least `i` of them are in the
FIFO or have been written, and at most `i + 3`, and nothing is written from cycle `L r` on. -/
theorem feed_stream {cfg : SMConfig} {im : Array (BitVec 16)} {L : Nat} {P Q : St → Prop}
    {segf : BitVec 8 → List Bool}
    (hbyte : ∀ p, P p → ∀ (b : BitVec 8) (bs : List (BitVec 8)) (h : Nat → Option (BitVec 8)),
      (bs ++ sent h L).length ≤ 4 →
      ∃ e, Q e ∧ feed h L ((p.fed (b :: bs)).chip cfg im) =
        (segf b, (e.fed (bs ++ sent h L)).chip cfg im))
    (hQ : ∀ e, Q e → P e)
    (hidle : ∀ e, Q e → ∀ m, (feed (fun _ => none) m ((e.fed []).chip cfg im)).1 =
      List.replicate m true) :
    ∀ (r : Nat) (p : St), P p → ∀ (b : BitVec 8) (bs : List (BitVec 8))
      (h : Nat → Option (BitVec 8)) (m : Nat),
      (∀ i, 1 ≤ i → i ≤ r →
        i ≤ (bs ++ sent h (L * i)).length ∧ (bs ++ sent h (L * i)).length ≤ i + 3) →
      (bs ++ sent h (L * r)).length = r → (∀ c, L * r ≤ c → h c = none) →
      (feed h (L * (r + 1) + m) ((p.fed (b :: bs)).chip cfg im)).1 =
        (b :: bs ++ sent h (L * r)).flatMap segf ++ List.replicate m true := by
  intro r
  induction r with
  | zero =>
      intro p hp b bs h m _ hlen hnone
      have hbs : bs = [] := by
        simpa [sent] using hlen
      have hh : h = fun _ => none := funext fun c => hnone c (by simp)
      subst hbs hh
      have hL : L * (0 + 1) + m = L + m := by simp
      obtain ⟨e, he, hf⟩ := hbyte p hp b [] (fun _ => none) (by simp [sent_none])
      rw [hL, feed_add, hf]
      simp [sent_none, hidle e he]
  | succ r ih =>
      intro p hp b bs h m hwin hlen hnone
      have h1 := hwin 1 (Nat.le_refl 1) (by omega)
      rw [Nat.mul_one] at h1
      have hL : L * (r + 1 + 1) + m = L + (L * (r + 1) + m) := by
        rw [Nat.mul_succ L (r + 1)]; omega
      have hsplit : ∀ k,
          bs ++ sent h (L + k) = (bs ++ sent h L) ++ sent (fun c => h (c + L)) k := by
        intro k; rw [sent_add, List.append_assoc]
      obtain ⟨e, he, hf⟩ := hbyte p hp b bs h (by omega)
      rw [hL, feed_add, hf]
      cases hq : bs ++ sent h L with
      | nil => simp [hq] at h1
      | cons b' bs' =>
          have hmul : ∀ i, L * (i + 1) = L + L * i := by
            intro i; rw [Nat.mul_succ]; omega
          have key : ∀ i, bs ++ sent h (L * (i + 1)) =
              b' :: (bs' ++ sent (fun c => h (c + L)) (L * i)) := by
            intro i; rw [hmul, hsplit, hq]; rfl
          have hrec := ih e (hQ e he) b' bs' (fun c => h (c + L)) m
            (by
              intro i hi1 hir
              have := hwin (i + 1) (by omega) (by omega)
              rw [key] at this
              simp only [List.length_cons] at this
              omega)
            (by
              have := hlen
              rw [key] at this
              simpa using this)
            (by
              intro c hc
              apply hnone
              rw [hmul]; omega)
          simp only [hrec, List.cons_append, key r, List.flatMap_cons, List.append_assoc]

/-! ## The transmitter -/

/-- The chip with the transmitter loaded on machine 0 (the image for divider 1) and switched on,
with an empty TX FIFO. -/
def loadedChip : ChipState := enable (loaded uartTxSm (uartTx 1)) (1 <<< uartTxSm)

/-- The transmitter's settings as the loader leaves them, with divider 1. -/
def cfg : SMConfig := loadedChip.cfg uartTxSm

/-- The program memory as the loader leaves it. -/
def im : Array (BitVec 16) := loadedChip.imem

/-- `loadedChip` as a chip with one machine. The machine is at its `pull` and hasn't executed
anything yet. -/
def bootSt : St :=
  St.setTx ⟨loadedChip.sm uartTxSm, loadedChip.shared, loadedChip.sync1, loadedChip.sync2⟩ []

/-- After the host has written the first byte to the empty FIFO, the chip is as `fed [b]` has it. -/
theorem bootSt_push (b : BitVec 8) : bootSt.push (b.setWidth 32) = bootSt.fed [b] := by
  unfold bootSt
  exact St.push_fed_nil _ b

/-- The machine and the shared state of `bootSt`. -/
def boot : Core := bootSt.core

/-- The levels of TX while `b` is sent, from the cycle after its `pull` to the cycle of the next
`pull`, at `p` cycles per bit. The line is high for one bit (the stop bit of the frame before, or
idle), then come the start bit and the eight data bits. -/
def seg (p : Nat) (b : BitVec 8) : List Bool :=
  List.replicate p true ++
    (List.replicate p false ++ (List.range 8).flatMap fun i => List.replicate p (b.getLsbD i))

/-- Windows `seg` followed by one high bit are one high bit followed by the frames. -/
theorem seg_frames (p : Nat) (bs : List (BitVec 8)) (tail : List Bool) :
    bs.flatMap (seg p) ++ (List.replicate p true ++ tail) =
      List.replicate p true ++ (bs.flatMap (frameLevels p) ++ tail) := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
      simp only [List.flatMap_cons, List.append_assoc, ih]
      simp [seg, frameLevels, List.append_assoc]

/-- `n` equal levels, each held for `D` clocks, are `n * D` equal levels. -/
theorem flatMap_replicate (n D : Nat) (x : Bool) :
    (List.replicate n x).flatMap (List.replicate D) = List.replicate (n * D) x := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.replicate_succ, List.flatMap_cons, ih, List.replicate_append_replicate,
        Nat.succ_mul, Nat.add_comm]

/-- The window at eight execution cycles per bit, cut after the first cycle of the start bit, with
every level held for `D` clocks, is the window at `8 D` clocks per bit. -/
theorem seg_stretch (D : Nat) (b : BitVec 8) :
    (List.replicate 8 true ++ [false]).flatMap (List.replicate D) ++
        (List.replicate 7 false ++
          (List.range 8).flatMap fun i => List.replicate 8 (b.getLsbD i)).flatMap
            (List.replicate D) =
      seg (8 * D) b := by
  have h8 : D + 7 * D = 8 * D := by omega
  simp only [List.flatMap_append, flatMap_replicate, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.flatMap_assoc, seg, List.append_assoc]
  rw [← List.append_assoc (List.replicate D false), List.replicate_append_replicate, h8]

/-- The machine nine execution cycles after it pulled `b`. It has just begun the start bit. -/
def mid (b : BitVec 8) : Core := ((scanPullT cfg im 8 boot b).map (·.2)).getD boot

/-- The machine at its `pull`, after a frame whose last data bit was `t`. -/
def done (t : Bool) : Core :=
  ((scanT cfg im 71 (mid (if t then 0x80 else 0))).map (·.2)).getD boot

/-- The machine waiting at its `pull` with the FIFO empty. -/
def idle : Core := ((done true).setTx []).tick cfg im

/-- What the proof needs to know about the transmitter program. It's all in execution cycles, so it
holds for every clock divider at once, and each field can be decided by running the program. -/
structure Cert : Prop where
  /-- The chip, loaded and switched on, is `bootSt` as a whole chip, and its TX pin is high. -/
  loaded : loadedChip = bootSt.chip cfg im ∧ bootSt.lvl = true
  /-- For every byte `b`. From each of the three states at the `pull`, `b` is pulled and eight
  execution cycles later, none touching the FIFO or reading pins, the machine is in `mid b`: the
  line was high for eight cycles and the start bit has begun. From `mid b`, 71 execution
  cycles, none touching the FIFO or reading pins, finish the start bit, drive the data bits and
  end at the `pull`. -/
  frame : ∀ b : BitVec 8,
    scanPullT cfg im 8 boot b = some (List.replicate 8 true ++ [false], mid b) ∧
    scanPullT cfg im 8 (done false) b = some (List.replicate 8 true ++ [false], mid b) ∧
    scanPullT cfg im 8 (done true) b = some (List.replicate 8 true ++ [false], mid b) ∧
    scanT cfg im 71 (mid b) =
      some (List.replicate 7 false ++
        (List.range 8).flatMap (fun i => List.replicate 8 (b.getLsbD i)),
        if b.getLsbD 7 then done true else done false)
  /-- With the FIFO empty the `pull` stalls in `idle`, which repeats, reads no pin and holds the
  line high. -/
  stall : ((done false).setTx []).tick cfg im = idle ∧ ((done true).setTx []).tick cfg im = idle ∧
    idle.tick cfg im = idle ∧ idle.lvl = true ∧ idle.ready = true ∧
    idle.s.pinsBlind (blankEnv im) = true

attribute [irreducible] cfg im bootSt boot mid done idle

/-- The states in which the transmitter pulls a byte, whatever is in the synchronizer. -/
def AtPull (p : St) : Prop := p.core = boot ∨ p.core = done false ∨ p.core = done true

/-- The states at the `pull` after a frame. -/
def AtDone (p : St) : Prop := p.core = done false ∨ p.core = done true

/-- If `scanPullT` succeeds, the machine was ready to execute and doesn't read the pins. -/
theorem scanPullT_some {cfg : SMConfig} {im : Array (BitVec 16)} {k : Nat} {p : Core}
    {b : BitVec 8} {r : List Bool × Core} (h : scanPullT cfg im k p b = some r) :
    p.ready = true ∧ p.s.pinsBlind (blankEnv im) = true := by
  simp only [scanPullT] at h
  split at h
  next hrp =>
    simp only [Bool.and_eq_true, Core.pulls] at hrp
    exact ⟨hrp.1, hrp.2.2⟩
  next => simp at h

/-- One byte at any clock divider: `80 D` clocks from one `pull` to the next, and the levels of TX
are `seg (8 D) b`. -/
theorem feed_byte (C : Cert) (v : BitVec 16) {D : Nat} (hD : (cfg.withClkdiv v).div = D) (p : St)
    (hp : AtPull p) (b : BitVec 8) (bs : List (BitVec 8)) (h : Nat → Option (BitVec 8))
    (hroom : (bs ++ sent h (80 * D)).length ≤ 4) :
    ∃ e, AtDone e ∧ feed h (80 * D) ((p.fed (b :: bs)).chip (cfg.withClkdiv v) im) =
      (seg (8 * D) b, (e.fed (bs ++ sent h (80 * D))).chip (cfg.withClkdiv v) im) := by
  have hD0 : 0 < D := hD ▸ SMConfig.div_pos _
  have hpre : scanPullT cfg im 8 p.core b = some (List.replicate 8 true ++ [false], mid b) := by
    rcases hp with hp | hp | hp <;> rw [hp]
    · exact (C.frame b).1
    · exact (C.frame b).2.1
    · exact (C.frame b).2.2.1
  obtain ⟨e1, he1, hc1⟩ := scanPull_ticks v hpre p rfl
  obtain ⟨e2, he2, hc2⟩ := scan_ticks v 71 _ _ _ (C.frame b).2.2.2 e1 hc1
  rw [hD] at he1 he2
  refine ⟨e2, ?_, ?_⟩
  · unfold AtDone
    rw [hc2]
    cases b.getLsbD 7 <;> simp
  · have hk : 80 * D = (D * (8 + 1) - 1 + 1) + D * 71 := by omega
    have hsent : bs ++ sent h (80 * D) =
        (bs ++ sent h (D * (8 + 1) - 1 + 1)) ++
          sent (fun c => h (c + (D * (8 + 1) - 1 + 1))) (D * 71) := by
      rw [hk, sent_add, List.append_assoc]
    have hroom1 : (bs ++ sent h (D * (8 + 1) - 1 + 1)).length ≤ 4 := by
      have := hroom
      rw [hsent, List.length_append] at this
      omega
    rw [hsent, hk, feed_add, feed_scanPull he1 bs h hroom1,
      feed_scan he2 _ _ (by rw [← hsent]; exact hroom), seg_stretch]

/-- The machine waits at its `pull` with the FIFO empty, somewhere in a period of its divider. -/
def Idling (q : St) : Prop := q.sh = idle.sh ∧ ∃ j, q.s = { idle.s with divCount := j }

/-- The line is high while the machine waits. -/
theorem lvl_idle (C : Cert) (q : St) (h : q.sh = idle.sh) : q.lvl = true := by
  have : q.lvl = idle.lvl := by simp [St.lvl, Core.lvl, h]
  rw [this, C.stall.2.2.2.1]

/-- A machine that waits still waits one clock later, with the line high. -/
theorem idling_next (C : Cert) (v : BitVec 16) {q : St} (hq : Idling q) :
    Idling (q.next (cfg.withClkdiv v) im) ∧ (q.next (cfg.withClkdiv v) im).lvl = true := by
  obtain ⟨hsh, j, hs⟩ := hq
  obtain ⟨hhe, hdc⟩ := Core.ready_iff C.stall.2.2.2.2.1
  cases j with
  | zero =>
      have hcore : q.core = idle := by
        have : q.s = idle.s := by rw [hs]; exact SMState.divCount_eta _ hdc
        simp [St.core, this, hsh]
      have hn := St.next_tick (cfg := cfg) (im := im) (q := q) v
        (by rw [hcore]; exact C.stall.2.2.2.2.1)
        (by rw [show q.s = idle.s from congrArg Core.s hcore]; exact C.stall.2.2.2.2.2)
      rw [hcore, C.stall.2.2.1, hdc] at hn
      simp only [ite_true] at hn
      have hsh' : (q.next (cfg.withClkdiv v) im).sh = idle.sh := congrArg Core.sh hn
      exact ⟨⟨hsh', _, congrArg Core.s hn⟩, lvl_idle C _ hsh'⟩
  | succ j =>
      obtain ⟨_, hn⟩ := St.next_wait (cfg := cfg.withClkdiv v) (im := im) (q := q)
        (by rw [hs]; exact hhe) (by rw [hs]; simp)
      have hs' : (q.next (cfg.withClkdiv v) im).s = { q.s with divCount := q.s.divCount - 1 } :=
        congrArg Core.s hn
      have hsh' : (q.next (cfg.withClkdiv v) im).sh = q.sh := congrArg Core.sh hn
      refine ⟨⟨hsh'.trans hsh, j, ?_⟩, lvl_idle C _ (hsh'.trans hsh)⟩
      rw [hs', hs]
      simp

/-- A machine that waits keeps the line high for any number of clocks. -/
theorem feed_idling (C : Cert) (v : BitVec 16) : ∀ (m : Nat) (q : St), Idling q →
    (feed (fun _ => none) m (q.chip (cfg.withClkdiv v) im)).1 = List.replicate m true
  | 0, _, _ => rfl
  | m + 1, q, hq => by
      obtain ⟨hq', hl⟩ := idling_next C v hq
      simp [feed, cyc_chip, outputs_chip, hl, feed_idling C v m _ hq', List.replicate_succ]

/-- At any clock divider the line stays high once the FIFO is empty. -/
theorem feed_idle (C : Cert) (v : BitVec 16) (e : St) (he : AtDone e) (m : Nat) :
    (feed (fun _ => none) m ((e.fed []).chip (cfg.withClkdiv v) im)).1 =
      List.replicate m true := by
  cases m with
  | zero => rfl
  | succ m =>
      have hcore : (e.fed []).core = e.core.setTx [] := rfl
      obtain ⟨hr, hp⟩ : e.core.ready = true ∧ e.core.s.pinsBlind (blankEnv im) = true := by
        rcases he with he | he <;> rw [he]
        · exact scanPullT_some (C.frame 0).2.1
        · exact scanPullT_some (C.frame 0).2.2.1
      have htick : (e.fed []).core.tick cfg im = idle := by
        rw [hcore]
        rcases he with he | he <;> rw [he]
        · exact C.stall.1
        · exact C.stall.2.1
      obtain ⟨_, hdc⟩ := Core.ready_iff C.stall.2.2.2.2.1
      have hn := St.next_tick (cfg := cfg) (im := im) (q := e.fed []) v hr hp
      rw [htick, hdc] at hn
      simp only [ite_true] at hn
      have hsh : ((e.fed []).next (cfg.withClkdiv v) im).sh = idle.sh := congrArg Core.sh hn
      have hi : Idling ((e.fed []).next (cfg.withClkdiv v) im) := ⟨hsh, _, congrArg Core.s hn⟩
      simp [feed, cyc_chip, outputs_chip, lvl_idle C _ hsh, feed_idling C v m _ hi,
        List.replicate_succ]

/-- The host writes machine 0's clock divider register. -/
theorem hostWrite_clkdiv_chip (cfg : SMConfig) (im : Array (BitVec 16)) (q : St) (w : Word) :
    (q.chip cfg im).hostWrite (Reg.smClkdiv uartTxSm) w =
      q.chip (cfg.withClkdiv (clkdivOfWord w)) im := by
  simp [ChipState.hostWrite, Reg.smClkdiv, Reg.smBase, uartTxSm, Reg.ctrl, Reg.fdebug, Reg.irq,
    Reg.irqForce, Reg.gpioOeInv, Reg.gpioOutInv, Reg.gpioInInv, ChipState.smOfAddr, St.chip,
    ChipState.cfg, ChipState.setCfg]

/-- The theorem for the value `v` in the clock divider register. `uart_tx_stream` says it for a
divider `d`. -/
theorem stream (C : Cert) (v : BitVec 16) {D : Nat} (hD : (cfg.withClkdiv v).div = D)
    (b : BitVec 8) (h : Nat → Option (BitVec 8)) (n m : Nat)
    (hwin : ∀ i, 1 ≤ i → i ≤ n →
      i ≤ (sent h (80 * D * i)).length ∧ (sent h (80 * D * i)).length ≤ i + 3)
    (hn : (sent h (80 * D * n)).length = n) (hend : ∀ c, 80 * D * n ≤ c → h c = none) :
    pinTrace (runHost
        (push (loadedChip.hostWrite (Reg.smClkdiv uartTxSm) (clkdivToWord v)) uartTxSm
          (b.setWidth 32))
        (fun c => (h c).map txWrite) idleEnv (8 * D + 1 + 80 * D * (n + 1) + m)) uartTxPin =
      List.replicate (8 * D + 1) true ++ (b :: sent h (80 * D * n)).flatMap (frameLevels (8 * D)) ++
        List.replicate m true := by
  have hstart : push (loadedChip.hostWrite (Reg.smClkdiv uartTxSm) (clkdivToWord v)) uartTxSm
      (b.setWidth 32) = (bootSt.fed [b]).chip (cfg.withClkdiv v) im := by
    have : ∀ st : ChipState, push st uartTxSm (b.setWidth 32) =
        st.hostWrite (Reg.txf uartTxSm) (b.setWidth 32) := fun _ => rfl
    rw [this, C.loaded.1, hostWrite_clkdiv_chip, clkdivOfWord_toWord, hostWrite_chip, bootSt_push]
  have hN : 8 * D + 1 + 80 * D * (n + 1) + m = (80 * D * (n + 1) + (8 * D + m)) + 1 := by omega
  have hboot : AtPull bootSt := Or.inl (by unfold boot; rfl)
  have hs := feed_stream (cfg := cfg.withClkdiv v) (im := im) (L := 80 * D) (P := AtPull)
    (Q := AtDone) (segf := seg (8 * D))
    (fun p hp b bs h hroom => feed_byte C v hD p hp b bs h hroom)
    (fun e he => Or.inr he) (fun e he m => feed_idle C v e he m)
    n bootSt hboot b [] h (8 * D + m)
    (by simpa using hwin) (by simpa using hn) hend
  rw [hN, pinTrace_runHost, hstart, outputs_chip, St.lvl_fed, C.loaded.2]
  rw [hs, ← List.replicate_append_replicate, List.singleton_append, seg_frames,
    List.replicate_succ]
  simp [List.append_assoc]

/-- A host that writes one byte per frame: `bs[i]` in cycle `L i`. -/
def paced (L : Nat) (bs : List (BitVec 8)) (c : Nat) : Option (BitVec 8) :=
  if c % L = 0 then bs[c / L]? else none

/-- A host that writes nothing in the first `n` cycles has sent nothing by then. -/
theorem sent_eq_nil (h : Nat → Option (BitVec 8)) (n : Nat) (hn : ∀ c, c < n → h c = none) :
    sent h n = [] := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
      simp [sent, hn 0 (Nat.zero_lt_succ n),
        ih (fun c => h (c + 1)) fun c hc => hn (c + 1) (by omega)]

/-- Before cycle `L i` the paced host has written the first `i` bytes. -/
theorem sent_paced (L : Nat) (hL : 0 < L) (bs : List (BitVec 8)) (i : Nat) :
    sent (paced L bs) (L * i) = bs.take i := by
  induction i with
  | zero => rfl
  | succ i ih =>
      obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
      rw [Nat.mul_succ, sent_add, ih, List.take_add_one]
      congr 1
      have h0 : paced (k + 1) bs (0 + (k + 1) * i) = bs[i]? := by
        simp [paced, Nat.mul_mod_right]
      have hrest : sent (fun c => paced (k + 1) bs (c + 1 + (k + 1) * i)) k = [] := by
        apply sent_eq_nil
        intro c hc
        have : (c + 1 + (k + 1) * i) % (k + 1) = c + 1 := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        simp [paced, this]
      simp only [sent, h0, hrest, List.append_nil]

end UartTx

/-! ## Bytes by nibbles -/

/-- A byte is its high nibble followed by its low nibble. -/
theorem byte_split (b : BitVec 8) : b.extractLsb' 4 4 ++ b.extractLsb' 0 4 = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 4
  · simp [h]
  · have h1 : i - 4 < 4 := by omega
    have h2 : 4 + (i - 4) = i := by omega
    simp [h, h1, h2]

/-- What holds for every pair of nibbles holds for every byte. -/
theorem forall_byte {P : BitVec 8 → Prop} (h : ∀ hi lo : BitVec 4, P (hi ++ lo)) (b : BitVec 8) :
    P b :=
  byte_split b ▸ h _ _

/-- What holds for the sixteen nibbles from 0 to 15 holds for every nibble. -/
theorem forall_nibble {P : BitVec 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12)
    (h13 : P 13) (h14 : P 14) (h15 : P 15) (x : BitVec 4) : P x := by
  have h : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨
      x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 := by
    revert x; decide
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> assumption

/-! ## The certificate and the theorems -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- **The certificate of the transmitter program.** Lean's kernel decides it alone
(`decide +kernel`). The part about all 256 bytes is split by the high four bits into sixteen checks
of sixteen bytes, which keeps the memory for building this file under 2 GB. -/
theorem UartTx.cert : UartTx.Cert :=
  ⟨by decide +kernel, by apply forall_byte; apply forall_nibble <;> decide +kernel,
    by decide +kernel⟩

/-- The chip after the host has loaded the transmitter (the image of `uartTx 1`), switched it on,
and written `d` to its clock divider register and the byte `b` to its TX FIFO. For `d = 1` and
`d = 3` this is `uartTxStart d b` (`uartTxStart_eq_at`). -/
def uartTxAt (d : Nat) (b : BitVec 8) : ChipState :=
  push ((enable (loaded uartTxSm (uartTx 1)) (1 <<< uartTxSm)).hostWrite (Reg.smClkdiv uartTxSm)
    (clkdivToWord (BitVec.ofNat 16 d))) uartTxSm (b.setWidth 32)

open UartTx in
/-- **The UART transmitter sends any list of bytes, of any length, one 8N1 frame right after the
other, at every clock divider.**

This is about the transmitter program on the whole chip model, with nothing connected to the pads,
for every divider `d` from 1 to 65535. The chip starts in `uartTxAt d b`: the transmitter is loaded
on machine 0 and switched on, `d` is in its clock divider register and the byte `b` in its TX FIFO.
In cycle `c` the host writes the byte `h c`, if there is one, to the TX FIFO, and it does nothing
else.

The premises are about the host. It writes `n` bytes in all (`hn`, `hend`). And before cycle
`80 d i`, in which the transmitter pulls byte number `i`, it has written at least `i` of them and at
most `i + 3` (`hwin`), so the byte is there when it's pulled, and the FIFO with its four places is
never written while it's full. Then, for every number `m` of idle cycles at the end, the TX pin is
high for `8 d + 1` cycles, has the frames of `b` and of the written bytes in order, `8 d` cycles per
bit without a gap, and stays high. -/
theorem uart_tx_stream (d : Nat) (hd : 0 < d) (hd' : d < 65536) (b : BitVec 8)
    (h : Nat → Option (BitVec 8)) (n m : Nat)
    (hwin : ∀ i, 1 ≤ i → i ≤ n →
      i ≤ (sent h (80 * d * i)).length ∧ (sent h (80 * d * i)).length ≤ i + 3)
    (hn : (sent h (80 * d * n)).length = n) (hend : ∀ c, 80 * d * n ≤ c → h c = none) :
    pinTrace (runHost (uartTxAt d b) (fun c => (h c).map txWrite) idleEnv
        (8 * d + 1 + 80 * d * (n + 1) + m)) uartTxPin =
      List.replicate (8 * d + 1) true ++ (b :: sent h (80 * d * n)).flatMap (frameLevels (8 * d)) ++
        List.replicate m true :=
  stream cert (BitVec.ofNat 16 d) (SMConfig.div_ofNat _ hd hd') b h n m hwin hn hend

set_option maxRecDepth 100000 in
/-- For the dividers 1 and 3, loading the image of `uartTx d` gives the same chip as loading the
image of `uartTx 1` and then writing `d` to the clock divider register. Lean's kernel runs the
loader for both. Any other divider is one more line of the same kind. -/
theorem uartTxStart_eq_at {d : Nat} (hd : d = 1 ∨ d = 3) (b : BitVec 8) :
    uartTxStart d b = uartTxAt d b := by
  have h1 : enable (loaded uartTxSm (uartTx 1)) (1 <<< uartTxSm) =
      (enable (loaded uartTxSm (uartTx 1)) (1 <<< uartTxSm)).hostWrite (Reg.smClkdiv uartTxSm)
        (clkdivToWord (BitVec.ofNat 16 1)) := by decide +kernel
  have h3 : enable (loaded uartTxSm (uartTx 3)) (1 <<< uartTxSm) =
      (enable (loaded uartTxSm (uartTx 1)) (1 <<< uartTxSm)).hostWrite (Reg.smClkdiv uartTxSm)
        (clkdivToWord (BitVec.ofNat 16 3)) := by decide +kernel
  rcases hd with rfl | rfl
  · unfold uartTxStart uartTxAt
    rw [← h1]
  · unfold uartTxStart uartTxAt
    rw [h3]

/-- One frame and then idle for any number of cycles `m`, for the dividers 1 and 3. This is
`uart_tx_stream` with a host that writes nothing more. -/
theorem uart_tx_frame {d : Nat} (hd : d = 1 ∨ d = 3) (b : BitVec 8) (m : Nat) :
    uartTxTrace d b m = uartTxExpected d b m := by
  have h := uart_tx_stream d (by omega) (by omega) b (fun _ => none) 0 m (fun i h1 h0 => by omega)
    (by simp [UartTx.sent]) (fun _ _ => rfl)
  rw [← uartTxStart_eq_at hd] at h
  simp only [uartTxTrace, uartTxExpected, runCollect_eq]
  simpa [UartTx.sent, UartTx.idleEnv] using h

/-- **Every byte goes out as a correct 8N1 frame**, with the divider set to 1. -/
theorem uart_tx_frame_div1 : ∀ b : BitVec 8, uartTxTrace 1 b 16 = uartTxExpected 1 b 16 :=
  fun b => uart_tx_frame (.inl rfl) b 16

/-- **Every byte goes out as a correct 8N1 frame**, with the divider set to 3, which the scenarios
use. -/
theorem uart_tx_frame_div3 : ∀ b : BitVec 8, uartTxTrace 3 b 16 = uartTxExpected 3 b 16 :=
  fun b => uart_tx_frame (.inr rfl) b 16

open UartTx in
/-- **Every list of bytes, at every divider, with one host that is always in time.** The host
`paced` writes `bs[i]` in cycle `80 d i`, one byte per frame, each as the transmitter pulls the one
before. So `uart_tx_stream` applies, and the TX pin has `b` and then `bs`, of any length, one frame
right after the other. It also shows that the premises of `uart_tx_stream` can be met for every
length. -/
theorem uart_tx_paced (d : Nat) (hd : 0 < d) (hd' : d < 65536) (b : BitVec 8)
    (bs : List (BitVec 8)) (m : Nat) :
    pinTrace (runHost (uartTxAt d b) (fun c => (paced (80 * d) bs c).map txWrite) idleEnv
        (8 * d + 1 + 80 * d * (bs.length + 1) + m)) uartTxPin =
      List.replicate (8 * d + 1) true ++ (b :: bs).flatMap (frameLevels (8 * d)) ++
        List.replicate m true := by
  have hL : 0 < 80 * d := by omega
  have h := uart_tx_stream d hd hd' b (paced (80 * d) bs) bs.length m
    (fun i _ hi => by rw [sent_paced _ hL, List.length_take]; omega)
    (by rw [sent_paced _ hL, List.length_take]; omega)
    (fun c hc => by
      have : bs.length ≤ c / (80 * d) :=
        (Nat.le_div_iff_mul_le hL).2 (by rw [Nat.mul_comm]; exact hc)
      simp [paced, List.getElem?_eq_none this])
  rw [sent_paced _ hL, List.take_length] at h
  exact h

end Proofs

end Corollary
