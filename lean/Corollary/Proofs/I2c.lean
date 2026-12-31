import Corollary.Lanes.Trace

/-!
# I2C reads and writes

I2C is a bus of two wires, a clock (SCL) and data (SDA). Nobody ever drives them high, they only
pull them low or let go. A transfer begins with a START (SDA falls while SCL is high), has nine
clocks per byte, the ninth for the acknowledge, and ends with a STOP (SDA rises while SCL is high).

Our I2C controllers run on machine 1 (`i2cSm`) against a model of a target that acknowledges
everything, keeps the bytes it is sent and answers reads from a list. The runs and the timing are
written once, for any `I2cMaster` (a firmware, its pins and how the host makes START and STOP). The
theorems here are about the program from the pico-examples at divider 1:

* `i2c_write_delivers`: for every byte, START, address 0x42 for a write, the byte and STOP deliver
  exactly the address byte and the data byte to the target, and no interrupt flag is up at the end
  (the program raises one if a byte isn't acknowledged).
* `i2c_read_receives`: for every byte that the target holds, START, address 0x42 for a read, one
  byte that the controller doesn't acknowledge, and STOP leave the echo of the address and that byte
  in the RX FIFO.

`Corollary.Proofs.I2cRates` has the same at the standard rates and `Corollary.Proofs.I2cFast` the
program for fast mode. Each theorem is one transfer from reset for each value of the byte. Lean's
kernel runs the packed chip model of `Corollary.Lanes`, all bytes at once.
-/

namespace Corollary.Proofs

open Programs

-- the kernel evaluates the runs, and the elaborator must not try to
attribute [local irreducible] runFeed ChipState.step ChipState.hostWrite
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- one evaluation at a time, so that their memory does not add up
set_option Elab.async false

/-- An I2C controller to test: its firmware for each divider, its two pins, and how the host builds
START and STOP. `rep` is how many table entries each level on the bus is held for, and `free` how
many entries the bus stays free after a STOP. -/
structure I2cMaster where
  fw : Nat → Firmware
  sda : Nat
  scl : Nat
  rep : Nat := 1
  free : Nat := 1

/-- The program from the pico-examples, with START and STOP as its C driver sends them. -/
def picoI2c : I2cMaster := { fw := i2c, sda := i2cSda, scl := i2cScl }

/-- `i2c_fast`, with the bus left free for two table entries after a STOP. -/
def fastI2c : I2cMaster := { fw := i2cFast, sda := i2cFastSda, scl := i2cFastScl, free := 2 }

namespace I2cMaster

/-- The chip with the controller loaded at divider `d` and switched on. -/
def start (m : I2cMaster) (d : Nat) : ChipState := enable (loaded i2cSm (m.fw d)) (1 <<< i2cSm)

/-- A target on the controller's two pins, with these bytes to hand out on reads. -/
def env (m : I2cMaster) (readData : List (BitVec 8)) : Env :=
  .i2cSlave { sda := m.sda, scl := m.scl, readData := readData }

/-- The words that make a START. -/
def startSeq (m : I2cMaster) : List Word := i2cStartSeq m.rep
/-- The words that make a STOP. -/
def stopSeq (m : I2cMaster) : List Word := i2cStopSeq m.rep m.free
/-- The words that make a repeated START, which begins a new transfer without a STOP in between. -/
def restartSeq (m : I2cMaster) : List Word := i2cRestartSeq m.rep

end I2cMaster

/-- The address of the target, seven bits. -/
def i2cAddr : BitVec 8 := 0x42

/-- The address byte for a write: the address and then a 0. -/
def i2cAddrW : Word := i2cData (i2cAddr <<< 1) false true
/-- The address byte for a read: the address and then a 1. -/
def i2cAddrR : Word := i2cData ((i2cAddr <<< 1) ||| 1) false true

/-- What the host pushes to write one byte. -/
def i2cWriteWords (m : I2cMaster) (data : BitVec 8) : List Word :=
  m.startSeq ++ [i2cAddrW, i2cData data true true] ++ m.stopSeq

/-- What the host pushes to read one byte. -/
def i2cReadWords (m : I2cMaster) : List Word :=
  m.startSeq ++ [i2cAddrR, i2cData 0xFF true true] ++ m.stopSeq

/-- Four bytes in two transfers, queued back to back: an address, a repeated START, a read of one
byte, STOP, then START, the byte `b` (which the target takes for an address), STOP. Every kind of
START and STOP is in it, and four bytes are what the RX FIFO holds. -/
def i2cTimingWords (m : I2cMaster) (b : BitVec 8) : List Word :=
  m.startSeq ++ [i2cAddrW] ++ m.restartSeq ++ [i2cAddrR, i2cData 0xFF true true] ++ m.stopSeq ++
    m.startSeq ++ [i2cData b true true] ++ m.stopSeq

/-- The I2C target, if there is one in this environment. -/
def slaveOf : Env → Option I2cSlave
  | .i2cSlave m => some m
  | _ => none

/-! ## Bus timing

Measured on the pad levels of SCL and SDA, so the target's drive is included. -/

/-- The levels at the pads in every cycle of a run, worked out again from what the chip put out. -/
def padsTrace (env : Env) (outs : List ChipOut) : List (BitVec 20) :=
  let rec go : List ChipOut → Nat → Env → List (BitVec 20)
    | [], _, _ => []
    | o :: os, cycle, env =>
        let (pads, env') := env.pads cycle o
        pads :: go os (cycle + 1) env'
  go outs 0 env

/-- What can happen on the bus in one cycle. -/
inductive BusEv where
  | sclRise | sclFall
  /-- SDA falls while SCL is high. -/
  | start
  /-- SDA rises while SCL is high. -/
  | stop
  /-- SDA changes otherwise. -/
  | sdaChange
  deriving DecidableEq, Repr

/-- The events of a trace with their cycles, the bus idle before it. An SDA change is listed
before an SCL change of the same cycle. -/
def busEvents (scl sda : Nat) (pads : List (BitVec 20)) : List (Nat × BusEv) :=
  let rec go : List (BitVec 20) → Nat → Bool → Bool → List (Nat × BusEv)
    | [], _, _, _ => []
    | p :: ps, i, c0, d0 =>
        let c := p.getLsbD scl
        let d := p.getLsbD sda
        (if d != d0 then [(i, if c0 && c then (if d then BusEv.stop else .start) else .sdaChange)]
          else []) ++
        (if c != c0 then [(i, if c then BusEv.sclRise else .sclFall)] else []) ++ go ps (i + 1) c d
  go pads 0 true true

/-- The shortest time from an event `a` to the next `b` with no other `a` or `b` between them, in
clocks, or `none` if that never happens. -/
def minGap (evs : List (Nat × BusEv)) (a b : BusEv) (none : Nat) : Nat :=
  let sel := evs.filter fun e => e.2 = a ∨ e.2 = b
  ((sel.zip (sel.drop 1)).filter fun (p, q) => p.2 = a ∧ q.2 = b).foldl
    (fun m (p, q) => min m (q.1 - p.1)) none

/-- The shortest case of each I2C bus time in a trace, in clocks. If the trace has no case of it,
the field is the length of the trace. The names after the comma are the ones in the I2C
specification. -/
structure I2cTiming where
  /-- SCL low, t_LOW. -/
  low : Nat
  /-- SCL high, t_HIGH. -/
  high : Nat
  /-- START to the falling edge of SCL, t_HD;STA. -/
  startHold : Nat
  /-- Rising edge of SCL to a repeated START, t_SU;STA. -/
  startSetup : Nat
  /-- Rising edge of SCL to STOP, t_SU;STO. -/
  stopSetup : Nat
  /-- STOP to the next START, t_BUF. -/
  busFree : Nat
  /-- An SDA change while SCL is low to the rising edge of SCL, t_SU;DAT. -/
  dataSetup : Nat
  deriving DecidableEq, Repr

/-- Measure the times of `I2cTiming` on the levels at the pads. -/
def i2cTiming (scl sda : Nat) (pads : List (BitVec 20)) : I2cTiming :=
  let evs := busEvents scl sda pads
  let gap := fun a b => minGap evs a b pads.length
  { low := gap .sclFall .sclRise, high := gap .sclRise .sclFall
    startHold := gap .start .sclFall, startSetup := gap .sclRise .start
    stopSetup := gap .sclRise .stop, busFree := gap .stop .start
    dataSetup := gap .sdaChange .sclRise }

/-! ## Runs -/

/-- What a run leaves behind. -/
structure I2cResult where
  /-- Bytes the target received, address bytes included. -/
  received : List Nat
  /-- The controller's RX FIFO. -/
  rx : List Word
  /-- The interrupt flags. The controller raises one on an unexpected NAK. -/
  irq : BitVec 8
  /-- The controller's CRC register. It's zero unless the settings switch the CRC unit on. -/
  crc : Word
  timing : I2cTiming
  deriving DecidableEq, Repr

/-- How long to run a transfer of two bytes at divider `d`. It ends after about `625 * d` cycles. -/
def i2cCyclesAt (d : Nat) : Nat := 700 * d

/-- Run the controller `m` at divider `d` for `cycles` clocks. The host pushes `words` whenever the
TX FIFO has room, and the target holds `readData`. -/
def i2cRun (m : I2cMaster) (d : Nat) (words : List Word) (readData : List (BitVec 8))
    (cycles : Nat) : I2cResult :=
  let (outs, st, env) := runFeed (m.start d) i2cSm words (m.env readData) cycles
  { received := ((slaveOf env).map I2cSlave.received).getD [], rx := (st.sm i2cSm).rx.data
    irq := st.shared.irq, crc := (st.sm i2cSm).crc
    timing := i2cTiming m.scl m.sda (padsTrace (m.env readData) outs) }

/-- Write `data`: the bytes that the target received, the interrupt flags, and the shortest low and
high phase of SCL in clocks. -/
def i2cWriteRunAt (m : I2cMaster) (d : Nat) (data : BitVec 8) : List Nat × BitVec 8 × Nat × Nat :=
  let r := i2cRun m d (i2cWriteWords m data) [] (i2cCyclesAt d)
  (r.received, r.irq, r.timing.low, r.timing.high)

/-- Read the target's byte `v`: the controller's RX FIFO, the interrupt flags, and the shortest low
and high phase of SCL in clocks. -/
def i2cReadRunAt (m : I2cMaster) (d : Nat) (v : BitVec 8) : List Word × BitVec 8 × Nat × Nat :=
  let r := i2cRun m d (i2cReadWords m) [v] (i2cCyclesAt d)
  (r.rx, r.irq, r.timing.low, r.timing.high)

/-- The two transfers of `i2cTimingWords`. The target holds `v`, and the second transfer sends the
complement of `v`. They end within `1400 * d` cycles. -/
def i2cTimingRunAt (m : I2cMaster) (d : Nat) (v : BitVec 8) : I2cResult :=
  i2cRun m d (i2cTimingWords m (~~~v)) [v] (1500 * d)

/-- What `i2cTimingRunAt` has to leave behind, for given bus times: the target received the two
addresses and the complement of `v`, the controller's FIFO holds the four bytes of the bus, and
every byte was acknowledged. -/
def i2cTimingExpected (v : BitVec 8) (t : I2cTiming) : I2cResult :=
  { received := [0x84, 0x85, (~~~v).toNat]
    rx := [0x84, 0x85, v.setWidth 32, (~~~v).setWidth 32], irq := 0, crc := 0, timing := t }

/-! ## Runs of the packed model -/

/-- `busEvents` on runs of equal pads, from cycle `i` on, with SCL and SDA at `c0` and `d0` before
it. -/
def eventsOf (scl sda : Nat) : List (Nat × BitVec 20) → Nat → Bool → Bool → List (Nat × BusEv)
  | [], _, _, _ => []
  | (0, _) :: r, i, c0, d0 => eventsOf scl sda r i c0 d0
  | (k + 1, p) :: r, i, c0, d0 =>
      Lanes.forceBool (p.getLsbD scl) fun c => Lanes.forceBool (p.getLsbD sda) fun d => Lanes.force (i + (k + 1)) fun j =>
      (if d != d0 then [(i, if c0 && c then (if d then BusEv.stop else .start) else .sdaChange)] else []) ++
        (if c != c0 then [(i, if c then BusEv.sclRise else .sclFall)] else []) ++ eventsOf scl sda r j c d

/-- Finding the events run by run gives the same as cycle by cycle. -/
theorem busEvents_expand (scl sda : Nat) (r : List (Nat × BitVec 20)) :
    busEvents scl sda (Lanes.expand r) = eventsOf scl sda r 0 true true := by
  have key : ∀ (r : List (Nat × BitVec 20)) i c0 d0,
      busEvents.go scl sda (Lanes.expand r) i c0 d0 = eventsOf scl sda r i c0 d0 := by
    intro r
    induction r with
    | nil => intro i c0 d0; simp [eventsOf, busEvents.go]
    | cons x r ih =>
        obtain ⟨k, p⟩ := x
        have stay : ∀ k i, busEvents.go scl sda (List.replicate k p ++ Lanes.expand r) i (p.getLsbD scl) (p.getLsbD sda) =
            eventsOf scl sda r (i + k) (p.getLsbD scl) (p.getLsbD sda) := by
          intro k
          induction k with
          | zero => intro i; simp [ih]
          | succ k ihk =>
              intro i
              rw [List.replicate_succ, List.cons_append, busEvents.go, ihk, show i + 1 + k = i + (k + 1) by omega]
              simp
        intro i c0 d0
        cases k with
        | zero => simp [eventsOf, ih]
        | succ k =>
            rw [Lanes.expand_cons, List.replicate_succ, List.cons_append, busEvents.go, stay, eventsOf]
            simp only [Lanes.forceBool_eq, Lanes.force_eq, show i + 1 + k = i + (k + 1) by omega]
  exact key r 0 true true

/-- `i2cTiming` on runs of equal pads. -/
def timingOf (scl sda : Nat) (r : List (Nat × BitVec 20)) : I2cTiming :=
  Lanes.forceSpine (eventsOf scl sda r 0 true true) fun evs => Lanes.force (Lanes.cycles r) fun len =>
  let gap := fun a b => minGap evs a b len
  { low := gap .sclFall .sclRise, high := gap .sclRise .sclFall
    startHold := gap .start .sclFall, startSetup := gap .sclRise .start
    stopSetup := gap .sclRise .stop, busFree := gap .stop .start
    dataSetup := gap .sdaChange .sclRise }

/-- Measuring the bus times run by run gives the same as cycle by cycle. -/
theorem i2cTiming_expand (scl sda : Nat) (r : List (Nat × BitVec 20)) :
    i2cTiming scl sda (Lanes.expand r) = timingOf scl sda r := by
  simp only [i2cTiming, timingOf, busEvents_expand, Lanes.length_expand, Lanes.force_eq, Lanes.forceSpine_eq]

/-- The pads a run records are the ones `padsTrace` replays from its outputs. -/
theorem padsTrace_run (w : Lanes.World) (n : Nat) : padsTrace w.env ((w.run n).1.map (·.1)) = (w.run n).1.map (·.2) := by
  have snoc : ∀ (os : List ChipOut) (o : ChipOut) (c : Nat) (env : Env),
      padsTrace.go (os ++ [o]) c env = padsTrace.go os c env ++
        [((os.foldl (fun (x : Nat × Env) o => (x.1 + 1, (x.2.pads x.1 o).2)) (c, env)).2.pads
          (os.foldl (fun (x : Nat × Env) o => (x.1 + 1, (x.2.pads x.1 o).2)) (c, env)).1 o).1] := by
    intro os o
    induction os with
    | nil => intro c env; simp [padsTrace.go]
    | cons o' os ih => intro c env; simp only [List.cons_append, padsTrace.go, List.foldl_cons, ih]
  have key : padsTrace.go ((w.run n).1.map (·.1)) 0 w.env = (w.run n).1.map (·.2) ∧
      ((w.run n).1.map (·.1)).foldl (fun (x : Nat × Env) o => (x.1 + 1, (x.2.pads x.1 o).2)) (0, w.env) =
        (n, (w.run n).2.env) := by
    induction n with
    | zero => simp [Lanes.World.run, padsTrace.go]
    | succ n ih =>
        have hr : w.run (n + 1) = ((w.run n).1 ++ [((w.run n).2.next n).1], ((w.run n).2.next n).2) := rfl
        rw [hr]
        simp only [List.map_append, List.map_cons, List.map_nil, snoc, ih.1, ih.2, List.foldl_append, List.foldl_cons,
          List.foldl_nil]
        exact ⟨rfl, rfl⟩
  exact key.1

/-- `i2cRun` from the trace, the final chip and the final environment. -/
def i2cResultOf (m : I2cMaster) (r : List (Nat × ChipOut × BitVec 20)) (st : ChipState) (env : Env) : I2cResult :=
  { received := ((slaveOf env).map I2cSlave.received).getD [], rx := (st.sm i2cSm).rx.data
    irq := st.shared.irq, crc := (st.sm i2cSm).crc
    timing := timingOf m.scl m.sda (Lanes.mapRuns (·.2) r) }

/-- The target of `I2cMaster.env` in every lane, holding the bytes `rs`. -/
def I2cMaster.peer {w : Nat} (m : I2cMaster) (rs : List (BitVec w → BitVec 8)) : Lanes.Peer :=
  .slave (.start (Lanes.ones (2 ^ w)) (Fin.ofNat 8 m.sda) (Fin.ofNat 8 m.scl) (rs.map Lanes.bytes))

/-- Each lane's target is the target of `I2cMaster.env` with that lane's bytes. -/
theorem I2cMaster.peer_at {w : Nat} {m : I2cMaster} (hp : m.sda < 8 ∧ m.scl < 8) (rs : List (BitVec w → BitVec 8))
    (sched : Nat → List (Nat × BitVec 20)) (b : BitVec w) : (m.peer rs).at sched b.toNat = m.env (rs.map (· b)) := by
  simp only [I2cMaster.peer, Lanes.Peer.at, Lanes.Slave.start_at b.isLt, I2cMaster.env, List.map_map, Function.comp_def,
    Lanes.get_bytes, Fin.val_ofNat, Nat.mod_eq_of_lt hp.1, Nat.mod_eq_of_lt hp.2]

/-- A property of `i2cRun` for every `b`, from one evaluation over all of them. Every `ws b` has `L`
words. -/
theorem i2cRun_of_check {w : Nat} {m : I2cMaster} {d N L : Nat} (hp : m.sda < 8 ∧ m.scl < 8)
    (hF : (m.start d).sms.size = numSM) {ws : BitVec w → List Word} {rs : List (BitVec w → BitVec 8)}
    (P : BitVec w → I2cResult → Bool)
    (h : Lanes.check (2 ^ w) (m.start d) (fun _ => []) (fun _ => N) (Lanes.still w N) (Lanes.feeds (m.start d) 1 ws [L] (m.peer rs))
      (List.range (2 ^ w)) (fun a r x => P (BitVec.ofNat w a) (i2cResultOf m r x.st x.env)) = true) (b : BitVec w) :
    P b (i2cRun m d (ws b) (rs.map (· b)) N) = true := by
  obtain ⟨r, h1, h2, h3⟩ := Lanes.feed_all (N := fun _ => N) (sched := fun _ => []) (P := fun b r st env => P b (i2cResultOf m r st env))
    hF h (m.peer_at hp rs _) b
  have hp := padsTrace_run ⟨m.start d, m.env (rs.map (· b)), .feed 1 (ws b)⟩ N
  rw [h1, ← h2, Lanes.map_expand] at hp
  have e : i2cRun m d (ws b) (rs.map (· b)) N = i2cResultOf m r
      (runFeed (m.start d) i2cSm (ws b) (m.env (rs.map (· b))) N).2.1
      (runFeed (m.start d) i2cSm (ws b) (m.env (rs.map (· b))) N).2.2 := by
    simp only [i2cRun, i2cResultOf]
    rw [← i2cTiming_expand, ← hp]
    rfl
  rw [e]
  exact h3

/-- If one evaluation over all 256 bytes passes its check, every single run of `i2cWriteRunAt` gives
what it should: the target has the address byte 0x84 and the byte, no interrupt flag is up, and the
shortest low and high phases of SCL are `low` and `high`. -/
theorem i2cWriteRunAt_of_check {m : I2cMaster} {d low high : Nat} (hp : m.sda < 8 ∧ m.scl < 8)
    (hF : (m.start d).sms.size = numSM)
    (h : Lanes.check (2 ^ 8) (m.start d) (fun _ => []) (fun _ => i2cCyclesAt d) (Lanes.still 8 (i2cCyclesAt d))
      (Lanes.feeds (m.start d) 1 (i2cWriteWords m) [(i2cWriteWords m 0).length] (m.peer (w := 8) [])) (List.range (2 ^ 8))
      (fun a r x => (fun (data : BitVec 8) (r : I2cResult) => (r.received, r.irq, r.timing.low, r.timing.high) ==
        ([0x84, data.toNat], 0, low, high)) (BitVec.ofNat 8 a) (i2cResultOf m r x.st x.env)) = true) (data : BitVec 8) :
    i2cWriteRunAt m d data = ([0x84, data.toNat], 0, low, high) :=
  eq_of_beq (i2cRun_of_check hp hF (rs := []) (fun (data : BitVec 8) (r : I2cResult) =>
    (r.received, r.irq, r.timing.low, r.timing.high) == ([0x84, data.toNat], 0, low, high)) h data)

/-- If one evaluation over all 256 bytes passes its check, every single run of `i2cReadRunAt` gives
what it should: the RX FIFO has the address byte 0x85 and the byte of the target, no interrupt flag
is up, and the shortest low and high phases of SCL are `low` and `high`. -/
theorem i2cReadRunAt_of_check {m : I2cMaster} {d low high : Nat} (hp : m.sda < 8 ∧ m.scl < 8)
    (hF : (m.start d).sms.size = numSM)
    (h : Lanes.check (2 ^ 8) (m.start d) (fun _ => []) (fun _ => i2cCyclesAt d) (Lanes.still 8 (i2cCyclesAt d))
      (Lanes.feeds (m.start d) 1 (fun _ : BitVec 8 => i2cReadWords m) [(i2cReadWords m).length] (m.peer [fun v => v]))
      (List.range (2 ^ 8)) (fun a r x => (fun (v : BitVec 8) (r : I2cResult) =>
        (r.rx, r.irq, r.timing.low, r.timing.high) == ([0x85, v.setWidth 32], 0, low, high))
        (BitVec.ofNat 8 a) (i2cResultOf m r x.st x.env)) = true) (v : BitVec 8) :
    i2cReadRunAt m d v = ([0x85, v.setWidth 32], 0, low, high) :=
  eq_of_beq (i2cRun_of_check hp hF (ws := fun _ => i2cReadWords m) (rs := [fun v => v]) (fun (v : BitVec 8) (r : I2cResult) =>
    (r.rx, r.irq, r.timing.low, r.timing.high) == ([0x85, v.setWidth 32], 0, low, high)) h v)

/-- If one evaluation over all `b` passes its check, every single run of `i2cTimingRunAt`, with the
byte `v b`, gives what it should (`i2cTimingExpected`). -/
theorem i2cTimingRunAt_of_check {w : Nat} {m : I2cMaster} {d : Nat} {t : I2cTiming} (hp : m.sda < 8 ∧ m.scl < 8)
    (hF : (m.start d).sms.size = numSM) (v : BitVec w → BitVec 8)
    (h : Lanes.check (2 ^ w) (m.start d) (fun _ => []) (fun _ => 1500 * d) (Lanes.still w (1500 * d))
      (Lanes.feeds (m.start d) 1 (fun b => i2cTimingWords m (~~~v b)) [(i2cTimingWords m 0).length] (m.peer [v]))
      (List.range (2 ^ w)) (fun a r x => (fun (b : BitVec w) (r : I2cResult) => r == i2cTimingExpected (v b) t)
        (BitVec.ofNat w a) (i2cResultOf m r x.st x.env)) = true) (b : BitVec w) :
    i2cTimingRunAt m d (v b) = i2cTimingExpected (v b) t :=
  eq_of_beq (i2cRun_of_check hp hF (ws := fun b => i2cTimingWords m (~~~v b)) (rs := [v])
    (fun (b : BitVec w) (r : I2cResult) => r == i2cTimingExpected (v b) t) h b)

/-- **Every byte that the controller writes arrives at the target, after the address byte, and was
acknowledged.** SCL is low for at least 15 clocks and high for at least 16. -/
theorem i2c_write_delivers :
    ∀ data : BitVec 8, i2cWriteRunAt picoI2c 1 data = ([0x84, data.toNat], 0, 15, 16) :=
  i2cWriteRunAt_of_check (by decide) (by decide +kernel) (by decide +kernel)

/-- **Every byte that the target holds is read back, after the echo of the address.** -/
theorem i2c_read_receives :
    ∀ v : BitVec 8, i2cReadRunAt picoI2c 1 v = ([0x85, v.setWidth 32], 0, 15, 16) :=
  i2cReadRunAt_of_check (by decide) (by decide +kernel) (by decide +kernel)

end Corollary.Proofs
