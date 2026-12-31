import Corollary.Lanes.Trace

/-!
# Bits on the SWD wire

SWD is the two-wire port that debuggers use to talk to ARM chips. The host gives the clock (SWCLK),
and both sides take turns on the one data line (SWDIO), with a *turnaround* bit in between during
which nobody drives it. A transaction is a request byte from the host, a three-bit acknowledge from
the target, and then 32 bits of data with a parity bit in one direction or the other.

Our SWD host runs on machine 0 against the target model of `Corollary.Programs.Swd`, which answers
OK, checks and keeps what it receives, and gives out a list of words on reads.

* `swd_write_delivers`: for every byte, a word built from it is written to DP register 8. The target
  gets the request byte that the host packed and the data word, all checks of framing and parity
  pass, and the RX FIFO has one word for the host, the acknowledge OK.
* `swd_read_returns`: for every byte, DP register 0 is read. The RX FIFO has the acknowledge OK, the
  word that the target holds and its parity bit, and the target has moved on to its next word.
* `swd_request_fields`: for every combination of APnDP, RnW, A[2] and A[3], the target decodes the
  request byte that the host packed, its checks pass, and the RX FIFO has what this kind of
  transaction calls for.
* `swd_write_wire`, `swd_read_wire`: the level of SWDIO before each rising edge of SWCLK is the
  stream of bits that the protocol asks for, which is written out below: request, turnaround (pulled
  up), acknowledge, then turnaround, data, parity for a write, or data, parity, turnaround for a
  read, and then eight idle cycles. That's 54 clocks exactly.

They are all stated at divider 2, which the scenarios use (SWCLK is 3.125 MHz with a 25 MHz clock),
and all but `swd_request_fields` again at divider 1, the setting of the firmware that
`corollary emit` writes. Lean's kernel runs all bytes in one evaluation (`Corollary.Lanes.Check`).
-/

namespace Corollary.Proofs

open Programs

-- the kernel evaluates the runs, and the elaborator must not try to
attribute [local irreducible] runCollect ChipState.step ChipState.hostWrite
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- one evaluation at a time, so that their memory does not add up
set_option Elab.async false

/-- The target model on the SWD pins, with these words to hand out on reads. -/
def swdEnv (readData : List Word) : Env :=
  .swdTarget { swclk := swdClk, swdio := swdIo, readData := readData }

/-- The chip with the SWD program loaded and switched on, and `words` (at most four) in its TX FIFO. -/
def swdStart (d : Nat) (words : List Word) : ChipState :=
  words.foldl (fun st w => push st swdSm w) (enable (loaded swdSm (swd d)) (1 <<< swdSm))

/-- The loop of `runPads`. -/
def runPadsAux : Nat → Nat → ChipState → Env → Array (ChipOut × BitVec 20) →
    List (ChipOut × BitVec 20) × ChipState × Env
  | 0, _, st, env, acc => (acc.toList, st, env)
  | n + 1, cycle, st, env, acc =>
      let o := st.outputs
      let (pads, env') := env.pads cycle o
      runPadsAux n (cycle + 1) (st.step pads none).1 env' (acc.push (o, pads))

/-- Like `runCollect`, but it also keeps the levels at the pads in every cycle, because that's the
only place where you see what the target drives. -/
def runPads (st : ChipState) (env : Env) (n : Nat) : List (ChipOut × BitVec 20) × ChipState × Env :=
  runPadsAux n 0 st env #[]

/-- `runPads` is the run of `Corollary.Lanes` with a host that does nothing. -/
theorem runPads_eq (st : ChipState) (env : Env) (n : Nat) :
    runPads st env n = (((Lanes.World.mk st env .idle).run n).1,
      ((Lanes.World.mk st env .idle).run n).2.st, ((Lanes.World.mk st env .idle).run n).2.env) := by
  have key : ∀ (w : Lanes.World) k c st env outs tr, w.run c = (tr, ⟨st, env, .idle⟩) →
      outs.toList = tr → runPadsAux k c st env outs =
        ((w.run (c + k)).1, (w.run (c + k)).2.st, (w.run (c + k)).2.env) := by
    intro w k
    induction k with
    | zero => intro c st env outs tr h ho; simp [runPadsAux, h, ho]
    | succ k ih =>
        intro c st env outs tr h ho
        rw [show c + (k + 1) = (c + 1) + k by omega, runPadsAux]
        exact ih (c + 1) (st.step (env.pads c st.outputs).1 none).1 (env.pads c st.outputs).2
          (outs.push (st.outputs, (env.pads c st.outputs).1)) (tr ++ [(st.outputs, (env.pads c st.outputs).1)])
          (by simp only [Lanes.World.run, h]; rfl) (by rw [Array.toList_push, ho])
  have := key ⟨st, env, .idle⟩ n 0 st env #[] [] rfl rfl
  rwa [Nat.zero_add] at this

attribute [local irreducible] runPads

/-- Enough cycles for one transaction. It's 54 periods of SWCLK of four execution cycles each and a
few longer low phases, about `225 * d` cycles. After that the machine waits with SWCLK low. -/
def swdCycles (d : Nat) : Nat := 240 * d + 16

/-- The SWD target, if there is one in this environment. -/
def targetOf : Env → Option SwdTarget
  | .swdTarget m => some m
  | _ => none

/-- The chip with the SWD program loaded and switched on. -/
def swdChip (d : Nat) : ChipState := enable (loaded swdSm (swd d)) (1 <<< swdSm)

/-- If one evaluation over every `b` says `P` about the runs with the words `ws b` against a target
that holds the words `rd`, then `P` holds for each run. -/
theorem swdRun_of_check {w d : Nat} (hF : (swdChip d).sms.size = numSM) (ws : BitVec w → List Word) (Ls : List Nat)
    (rd : List (BitVec w → Word)) (P : BitVec w → List (Nat × ChipOut × BitVec 20) → ChipState → Env → Bool)
    (h : Lanes.check (2 ^ w) (swdChip d) (fun _ => []) (fun _ => swdCycles d) (Lanes.still w (swdCycles d))
      (Lanes.queues (swdChip d) 0 ws Ls (.target (.start 12 3 (rd.map Lanes.words)))) (List.range (2 ^ w))
      (fun a r x => P (BitVec.ofNat w a) r x.st x.env) = true) (b : BitVec w) :
    ∃ r, (runPads (swdStart d (ws b)) (swdEnv (rd.map (· b))) (swdCycles d)).1 = Lanes.expand r ∧
      P b r (runPads (swdStart d (ws b)) (swdEnv (rd.map (· b))) (swdCycles d)).2.1
        (runPads (swdStart d (ws b)) (swdEnv (rd.map (· b))) (swdCycles d)).2.2 = true := by
  obtain ⟨r, h1, h2⟩ := Lanes.queue_all (N := fun _ => swdCycles d) (sched := fun _ => []) (P := fun b r x => P b r x.st x.env)
    hF h (env := fun b => swdEnv (rd.map (· b)))
    (fun b => by simp [Lanes.Peer.at, Lanes.Target.start_at, Lanes.get_words, swdEnv]; exact ⟨rfl, rfl⟩) b
  rw [runPads_eq, show swdStart d (ws b) = (ws b).foldl (fun st v => push st ((0 : Fin 3) : Nat) v) (swdChip d) from rfl]
  exact ⟨r, h1, h2⟩

/-- A data word with the byte at the top and at the bottom and its complement in between, so that
over the 256 values every bit is 0 and 1 and both parities occur. -/
def swdDataOf (b : BitVec 8) : Word := b ++ (0xA5 : BitVec 8) ++ ~~~b ++ b

/-! ## Reading the wire -/

/-- The levels of `data` in the cycle before each rising edge of `clock`. That's when an SWD host
reads, and when the target's bit from the edge before is still on the line. -/
def levelsBeforeRises (clock data : List Bool) : List Bool :=
  let rec go : List Bool → List Bool → Bool → Bool → List Bool
    | c :: cs, x :: xs, pc, px => (if c ∧ ¬pc then [px] else []) ++ go cs xs c x
    | _, _, _, _ => []
  go clock data false false

/-- The level at the pad of virtual GPIO `pin` in every cycle. -/
def padTrace (rows : List (ChipOut × BitVec 20)) (pin : Nat) : List Bool :=
  rows.map fun (_, p) => p.getLsbD pin

/-- Reading the levels of SWDIO before the rising edges of SWCLK run by run gives the same as cycle
by cycle. -/
theorem levelsBeforeRises_expand (r : List (Nat × ChipOut × BitVec 20)) :
    levelsBeforeRises (padTrace (Lanes.expand r) swdClk) (padTrace (Lanes.expand r) swdIo) =
      Lanes.beforeRises (fun x => x.2.getLsbD swdClk) (fun x => x.2.getLsbD swdIo) r false false := by
  have h : ∀ pin, padTrace (Lanes.expand r) pin = Lanes.expand (Lanes.mapRuns (fun x => x.2.getLsbD pin) r) := fun pin => by
    rw [← Lanes.map_expand]; rfl
  rw [h, h]
  apply Lanes.beforeRises_run (go := levelsBeforeRises.go)
  · intro pc px; simp [levelsBeforeRises.go]
  · intro c cs x xs pc px; rw [levelsBeforeRises.go]

/-- The acknowledge OK on the wire, ACK[0] first. -/
def swdAckOkBits : List Bool := [true, false, false]

/-- A write on the wire: request, turnaround (pulled up), acknowledge OK, turnaround, 32 data bits,
parity, eight idle cycles. -/
def swdWriteStream (b : BitVec 8) : List Bool :=
  lsbBits (swdRequestByte false false 2) ++ [true] ++ swdAckOkBits ++ [true] ++
    lsbBits (swdDataOf b) ++ [swdParity (swdDataOf b)] ++ List.replicate 8 false

/-- A read on the wire: request, turnaround, acknowledge OK, 32 data bits, parity, turnaround, eight
idle cycles. -/
def swdReadStream (b : BitVec 8) : List Bool :=
  lsbBits (swdRequestByte false true 0) ++ [true] ++ swdAckOkBits ++
    lsbBits (swdDataOf b) ++ [swdParity (swdDataOf b)] ++ [true] ++ List.replicate 8 false

/-! ## Write -/

/-- Write `swdDataOf b` to DP register 8 (SELECT). -/
def swdWriteRun (d : Nat) (b : BitVec 8) : List (ChipOut × BitVec 20) × ChipState × Env :=
  runPads (swdStart d (swdWrite false 2 (swdDataOf b))) (swdEnv []) (swdCycles d)

/-- What the target got (requests and written words, each with the result of its check), and what is
in the RX FIFO. -/
def swdWriteResult (d : Nat) (b : BitVec 8) : List (Nat × Bool) × List (Nat × Bool) × List Word :=
  let (_, st, env) := swdWriteRun d b
  match targetOf env with
  | some t => (t.requests, t.written, (st.sm swdSm).rx.data)
  | none => ([], [], [])

/-- From one evaluation over every byte, what a write at divider `d` does: the target gets the
request and the word, the host gets the acknowledge, and SWDIO is the stream of the protocol. -/
theorem swdWrite_of_check {d : Nat} (hF : (swdChip d).sms.size = numSM)
    (h : Lanes.check (2 ^ 8) (swdChip d) (fun _ => []) (fun _ => swdCycles d) (Lanes.still 8 (swdCycles d))
      (Lanes.queues (swdChip d) 0 (fun b : BitVec 8 => swdWrite false 2 (swdDataOf b)) [3] (.target (.start 12 3 [])))
      (List.range (2 ^ 8)) (fun a r x =>
        (match targetOf x.env with
          | some t => (t.requests, t.written, (x.st.sm swdSm).rx.data)
          | none => ([], [], [])) ==
            ([((swdRequestByte false false 2).toNat, true)], [((swdDataOf (BitVec.ofNat 8 a)).toNat, true)], [swdAckOk]) &&
        Lanes.beforeRises (fun x => x.2.getLsbD swdClk) (fun x => x.2.getLsbD swdIo) r false false ==
          swdWriteStream (BitVec.ofNat 8 a)) = true) (b : BitVec 8) :
    swdWriteResult d b =
        ([((swdRequestByte false false 2).toNat, true)], [((swdDataOf b).toNat, true)], [swdAckOk]) ∧
      levelsBeforeRises (padTrace (swdWriteRun d b).1 swdClk) (padTrace (swdWriteRun d b).1 swdIo) = swdWriteStream b := by
  obtain ⟨r, h1, h2⟩ := swdRun_of_check hF (fun b : BitVec 8 => swdWrite false 2 (swdDataOf b)) [3] []
    (fun b r st env => (match targetOf env with
      | some t => (t.requests, t.written, (st.sm swdSm).rx.data)
      | none => ([], [], [])) ==
        ([((swdRequestByte false false 2).toNat, true)], [((swdDataOf b).toNat, true)], [swdAckOk]) &&
      Lanes.beforeRises (fun x => x.2.getLsbD swdClk) (fun x => x.2.getLsbD swdIo) r false false == swdWriteStream b) h b
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  exact ⟨h2.1, by rw [swdWriteRun, show swdEnv [] = swdEnv (([] : List (BitVec 8 → Word)).map (· b)) from rfl, h1, levelsBeforeRises_expand, h2.2]⟩

/-- What a write does at divider 2, for the target, for the host and on the wire. -/
theorem swdWrite_div2 (b : BitVec 8) :
    swdWriteResult 2 b =
        ([((swdRequestByte false false 2).toNat, true)], [((swdDataOf b).toNat, true)], [swdAckOk]) ∧
      levelsBeforeRises (padTrace (swdWriteRun 2 b).1 swdClk) (padTrace (swdWriteRun 2 b).1 swdIo) = swdWriteStream b :=
  swdWrite_of_check (by decide +kernel) (by decide +kernel) b

/-- **Every data word reaches the target with a good parity bit**, after the request byte that the
host packed, and the RX FIFO has the acknowledge OK. -/
theorem swd_write_delivers : ∀ b : BitVec 8,
    swdWriteResult 2 b =
      ([((swdRequestByte false false 2).toNat, true)], [((swdDataOf b).toNat, true)], [swdAckOk]) :=
  fun b => (swdWrite_div2 b).1

/-- What a write does at divider 1, where SWCLK is a quarter of the core clock, for the target, for
the host and on the wire. -/
theorem swdWrite_div1 (b : BitVec 8) :
    swdWriteResult 1 b =
        ([((swdRequestByte false false 2).toNat, true)], [((swdDataOf b).toNat, true)], [swdAckOk]) ∧
      levelsBeforeRises (padTrace (swdWriteRun 1 b).1 swdClk) (padTrace (swdWriteRun 1 b).1 swdIo) = swdWriteStream b :=
  swdWrite_of_check (by decide +kernel) (by decide +kernel) b

/-- At divider 1, too, every data word reaches the target with a good parity bit, and the host gets
the acknowledge OK. -/
theorem swd_write_delivers_div1 : ∀ b : BitVec 8,
    swdWriteResult 1 b =
      ([((swdRequestByte false false 2).toNat, true)], [((swdDataOf b).toNat, true)], [swdAckOk]) :=
  fun b => (swdWrite_div1 b).1

/-! ## Read -/

/-- Read DP register 0 (DPIDR) from a target holding `swdDataOf b`. -/
def swdReadRun (d : Nat) (b : BitVec 8) : List (ChipOut × BitVec 20) × ChipState × Env :=
  runPads (swdStart d (swdRead false 0)) (swdEnv [swdDataOf b]) (swdCycles d)

/-- The requests that the target got, how many words it has handed out, and the RX FIFO. -/
def swdReadResult (d : Nat) (b : BitVec 8) : List (Nat × Bool) × Nat × List Word :=
  let (_, st, env) := swdReadRun d b
  match targetOf env with
  | some t => (t.requests, t.readIdx, (st.sm swdSm).rx.data)
  | none => ([], 0, [])

/-- The word with the parity bit that the machine pushes after the data. -/
def swdParityWord (w : Word) : Word := if swdParity w then 1 else 0

/-- From one evaluation over every byte, what a read at divider `d` does: the target gets the
request, the host gets the acknowledge, the word and its parity bit, and SWDIO is the stream of the
protocol. -/
theorem swdRead_of_check {d : Nat} (hF : (swdChip d).sms.size = numSM)
    (h : Lanes.check (2 ^ 8) (swdChip d) (fun _ => []) (fun _ => swdCycles d) (Lanes.still 8 (swdCycles d))
      (Lanes.queues (swdChip d) 0 (fun _ : BitVec 8 => swdRead false 0) [1] (.target (.start 12 3 [Lanes.words swdDataOf])))
      (List.range (2 ^ 8)) (fun a r x =>
        (match targetOf x.env with
          | some t => (t.requests, t.readIdx, (x.st.sm swdSm).rx.data)
          | none => ([], 0, [])) ==
            ([((swdRequestByte false true 0).toNat, true)], 1,
              [swdAckOk, swdDataOf (BitVec.ofNat 8 a), swdParityWord (swdDataOf (BitVec.ofNat 8 a))]) &&
        Lanes.beforeRises (fun x => x.2.getLsbD swdClk) (fun x => x.2.getLsbD swdIo) r false false ==
          swdReadStream (BitVec.ofNat 8 a)) = true) (b : BitVec 8) :
    swdReadResult d b =
        ([((swdRequestByte false true 0).toNat, true)], 1, [swdAckOk, swdDataOf b, swdParityWord (swdDataOf b)]) ∧
      levelsBeforeRises (padTrace (swdReadRun d b).1 swdClk) (padTrace (swdReadRun d b).1 swdIo) = swdReadStream b := by
  obtain ⟨r, h1, h2⟩ := swdRun_of_check hF (fun _ : BitVec 8 => swdRead false 0) [1] [swdDataOf]
    (fun b r st env => (match targetOf env with
      | some t => (t.requests, t.readIdx, (st.sm swdSm).rx.data)
      | none => ([], 0, [])) ==
        ([((swdRequestByte false true 0).toNat, true)], 1, [swdAckOk, swdDataOf b, swdParityWord (swdDataOf b)]) &&
      Lanes.beforeRises (fun x => x.2.getLsbD swdClk) (fun x => x.2.getLsbD swdIo) r false false == swdReadStream b) h b
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  exact ⟨h2.1, by rw [swdReadRun, show swdEnv [swdDataOf b] = swdEnv ([swdDataOf].map (· b)) from rfl, h1,
    levelsBeforeRises_expand, h2.2]⟩

/-- What a read does at divider 2, for the target, for the host and on the wire. -/
theorem swdRead_div2 (b : BitVec 8) :
    swdReadResult 2 b =
        ([((swdRequestByte false true 0).toNat, true)], 1, [swdAckOk, swdDataOf b, swdParityWord (swdDataOf b)]) ∧
      levelsBeforeRises (padTrace (swdReadRun 2 b).1 swdClk) (padTrace (swdReadRun 2 b).1 swdIo) = swdReadStream b :=
  swdRead_of_check (by decide +kernel) (by decide +kernel) b

/-- **Every word that the target holds comes back**: the acknowledge OK, the word, its parity bit. -/
theorem swd_read_returns : ∀ b : BitVec 8,
    swdReadResult 2 b =
      ([((swdRequestByte false true 0).toNat, true)], 1,
       [swdAckOk, swdDataOf b, swdParityWord (swdDataOf b)]) :=
  fun b => (swdRead_div2 b).1

/-- What a read does at divider 1, for the target, for the host and on the wire. -/
theorem swdRead_div1 (b : BitVec 8) :
    swdReadResult 1 b =
        ([((swdRequestByte false true 0).toNat, true)], 1, [swdAckOk, swdDataOf b, swdParityWord (swdDataOf b)]) ∧
      levelsBeforeRises (padTrace (swdReadRun 1 b).1 swdClk) (padTrace (swdReadRun 1 b).1 swdIo) = swdReadStream b :=
  swdRead_of_check (by decide +kernel) (by decide +kernel) b

/-- At divider 1, too, every word that the target holds comes back. -/
theorem swd_read_returns_div1 : ∀ b : BitVec 8,
    swdReadResult 1 b =
      ([((swdRequestByte false true 0).toNat, true)], 1,
       [swdAckOk, swdDataOf b, swdParityWord (swdDataOf b)]) :=
  fun b => (swdRead_div1 b).1

/-! ## Request fields -/

/-- The word that is written in the test of the request fields. -/
def swdFieldsData : Word := 0x89ABCDEF
/-- The word that the target holds in the test of the request fields. -/
def swdFieldsRead : Word := 0x2BA01477

/-- A transaction with its request fields taken from `f`: bit 0 is APnDP, bit 1 is RnW, bits 2 and 3
are A[3:2]. A write sends `swdFieldsData`, and a read finds `swdFieldsRead` in the target. -/
def swdFieldsRun (f : BitVec 4) : List (Nat × Bool) × List Word :=
  let apndp := f.getLsbD 0
  let rnw := f.getLsbD 1
  let a := f.extractLsb' 2 2
  let words := if rnw then swdRead apndp a else swdWrite apndp a swdFieldsData
  let (_, st, env) := runPads (swdStart 2 words) (swdEnv [swdFieldsRead]) (swdCycles 2)
  (((targetOf env).map (·.requests)).getD [], (st.sm swdSm).rx.data)

/-- **For all sixteen combinations of APnDP, RnW and A[3:2] the target decodes the request that the
host packed**, with its framing and parity right, and the RX FIFO has one word for a write and three
for a read. -/
theorem swd_request_fields : ∀ f : BitVec 4,
    swdFieldsRun f =
      ([((swdRequestByte (f.getLsbD 0) (f.getLsbD 1) (f.extractLsb' 2 2)).toNat, true)],
       if f.getLsbD 1 then [swdAckOk, swdFieldsRead, swdParityWord swdFieldsRead] else [swdAckOk]) := by
  intro f
  obtain ⟨r, -, h⟩ := swdRun_of_check (d := 2) (by decide +kernel)
    (fun f : BitVec 4 => if f.getLsbD 1 then swdRead (f.getLsbD 0) (f.extractLsb' 2 2)
      else swdWrite (f.getLsbD 0) (f.extractLsb' 2 2) swdFieldsData) [1, 3] [fun _ => swdFieldsRead]
    (fun f _ st env => (((targetOf env).map (·.requests)).getD [], (st.sm swdSm).rx.data) ==
      ([((swdRequestByte (f.getLsbD 0) (f.getLsbD 1) (f.extractLsb' 2 2)).toNat, true)],
       if f.getLsbD 1 then [swdAckOk, swdFieldsRead, swdParityWord swdFieldsRead] else [swdAckOk])) (by decide +kernel) f
  exact eq_of_beq h

/-! ## The wire -/

/-- **On a write, SWDIO before every rising edge of SWCLK is the stream that the protocol asks
for**, 54 clocks. -/
theorem swd_write_wire : ∀ b : BitVec 8,
    levelsBeforeRises (padTrace (swdWriteRun 2 b).1 swdClk) (padTrace (swdWriteRun 2 b).1 swdIo) =
      swdWriteStream b :=
  fun b => (swdWrite_div2 b).2

/-- **On a read, SWDIO before every rising edge of SWCLK is the stream that the protocol asks for**,
54 clocks. -/
theorem swd_read_wire : ∀ b : BitVec 8,
    levelsBeforeRises (padTrace (swdReadRun 2 b).1 swdClk) (padTrace (swdReadRun 2 b).1 swdIo) =
      swdReadStream b :=
  fun b => (swdRead_div2 b).2

/-- At divider 1, too, SWDIO on a write is the stream that the protocol asks for. -/
theorem swd_write_wire_div1 : ∀ b : BitVec 8,
    levelsBeforeRises (padTrace (swdWriteRun 1 b).1 swdClk) (padTrace (swdWriteRun 1 b).1 swdIo) =
      swdWriteStream b :=
  fun b => (swdWrite_div1 b).2

/-- At divider 1, too, SWDIO on a read is the stream that the protocol asks for. -/
theorem swd_read_wire_div1 : ∀ b : BitVec 8,
    levelsBeforeRises (padTrace (swdReadRun 1 b).1 swdClk) (padTrace (swdReadRun 1 b).1 swdIo) =
      swdReadStream b :=
  fun b => (swdRead_div1 b).2

end Corollary.Proofs
