import Corollary.Scenario

/-!
# Running programs inside proofs

To say "the UART sends this byte" as a theorem, we need a chip with the program loaded, something at
its pins, and a number of clocks. That's what is here: load a firmware exactly as the host would,
run the chip against an environment, and look at what its pins did. All of it is ordinary code that
runs, so the theorems in the files next to this one can be checked by running it.
-/

namespace Corollary.Proofs

open Programs

/-- Apply a list of host writes, one per cycle with nothing happening at the pads. That way an
instruction that the host asked for through INSTR is done before the next write. -/
def applyWrites (st : ChipState) (ops : List HostOp) : ChipState :=
  ops.foldl (fun st op => (st.step (BitVec.allOnes 20) (some op)).1) st

/-- What the host writes to load `fw` into machine `sm`: the same registers in the same order as
`loadFirmware` in the scenarios, without the timing. -/
def loadOps (sm : Nat) (fw : Firmware) (initPins : Option PinCtrl := none) : List HostOp :=
  (loadFirmware sm fw initPins 0 1).1.map (·.2)

/-- A chip with `fw` loaded on machine `sm` and initialized, not switched on yet. -/
def loaded (sm : Nat) (fw : Firmware) (initPins : Option PinCtrl := none) : ChipState :=
  -- one idle step after the writes lets the last host-executed instruction finish
  (applyWrites {} (loadOps sm fw initPins)).step (BitVec.allOnes 20) none |>.1

/-- Several firmwares loaded on their machines, one after the other, initialized and not switched on
yet. Programs that share the memory must start at different addresses (`Firmware.at`). -/
def loadedAll (fws : List (Nat × Firmware)) : ChipState :=
  (applyWrites {} (fws.flatMap fun (sm, fw) => loadOps sm fw)).step (BitVec.allOnes 20) none |>.1

/-- Switch on the machines in `mask`. They start in the next cycle. -/
def enable (st : ChipState) (mask : Nat) : ChipState :=
  st.hostWrite Reg.ctrl (BitVec.ofNat 32 mask)

/-- Push a word into machine `sm`'s TX FIFO. -/
def push (st : ChipState) (sm : Nat) (w : Word) : ChipState :=
  st.hostWrite (Reg.txf sm) w

/-- The loop of `runCollect`. It counts the cycles down so that Lean's kernel can run it. -/
def runCollectAux : Nat → Nat → ChipState → Env → Array ChipOut → List ChipOut × ChipState × Env
  | 0, _, st, env, outs => (outs.toList, st, env)
  | n + 1, cycle, st, env, outs =>
      let o := st.outputs
      let (pads, env') := env.pads cycle o
      runCollectAux n (cycle + 1) (st.step pads none).1 env' (outs.push o)

/-- Run the chip against an environment for `n` cycles. The result is what the outputs were at the
start of each cycle, the chip afterwards, and the environment afterwards. -/
def runCollect (st : ChipState) (env : Env) (n : Nat) : List ChipOut × ChipState × Env :=
  runCollectAux n 0 st env #[]

/-- The loop of `runFeed`. -/
def runFeedAux : Nat → Nat → Nat → List Word → ChipState → Env → Array ChipOut →
    List ChipOut × ChipState × Env
  | 0, _, _, _, st, env, outs => (outs.toList, st, env)
  | n + 1, cycle, sm, words, st, env, outs =>
      let o := st.outputs
      let (pads, env') := env.pads cycle o
      let (op, rest) :=
        match words with
        | w :: rest => if (st.sm sm).tx.isFull then (none, words) else (some (HostOp.write (Reg.txf sm) w), rest)
        | [] => (none, [])
      runFeedAux n (cycle + 1) sm rest (st.step pads op).1 env' (outs.push o)

/-- Like `runCollect`, with a host that pushes the next of `words` into the TX FIFO of machine `sm`
whenever there's room, at most one per cycle. -/
def runFeed (st : ChipState) (sm : Nat) (words : List Word) (env : Env) (n : Nat) :
    List ChipOut × ChipState × Env :=
  runFeedAux n 0 sm words st env #[]

/-- The loop of `runOps`. -/
def runOpsAux : Nat → Nat → List (Nat × HostOp) → ChipState → Env → Array ChipOut →
    List ChipOut × ChipState × Env
  | 0, _, _, st, env, outs => (outs.toList, st, env)
  | n + 1, cycle, ops, st, env, outs =>
      let o := st.outputs
      let (pads, env') := env.pads cycle o
      let op := (ops.find? (·.1 = cycle)).map (·.2)
      runOpsAux n (cycle + 1) ops (st.step pads op).1 env' (outs.push o)

/-- Like `runCollect`, with a host that does the actions `ops` at fixed cycles, at most one per
cycle, as in a scenario. -/
def runOps (st : ChipState) (env : Env) (n : Nat) (ops : List (Nat × HostOp)) :
    List ChipOut × ChipState × Env :=
  runOpsAux n 0 ops st env #[]

/-- The level that the chip puts out on virtual GPIO `pin` in every cycle: `uio_out` for 0 to 7,
`uo_out` for 8 to 14. -/
def pinTrace (outs : List ChipOut) (pin : Nat) : List Bool :=
  outs.map fun o => if pin < 8 then o.uioOut.getLsbD pin else o.uoOut.getLsbD (pin - 8)

/-- The levels of `data` at the rising edges of `clock`, in order. That's what the other side of a
clocked bus reads. -/
def sampleAtRises (clock data : List Bool) : List Bool :=
  let rec go : List Bool → List Bool → Bool → List Bool
    | c :: cs, x :: xs, prev => (if c ∧ ¬prev then [x] else []) ++ go cs xs c
    | _, _, _ => []
  go clock data false

/-- Nothing happens at the pads: they stay at `v`. -/
def constEnv (v : BitVec 20) : Env := .stimulus [(0, v)]

end Corollary.Proofs
