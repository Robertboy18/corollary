import Corollary.Programs.Usb
import Corollary.Programs.I2c
import Corollary.Proofs.Isa
import Corollary.SM

/-!
# Relocating a program

If two programs share the memory, one of them has to start at an address other than 0.
`Programs.relocate` moves a program by adding the new start to the target of every `jmp`, and
nothing else. Is that enough? `tick_moved` says when it is, for every configuration, state, level at
the pins and instruction. Take a machine whose memory holds the moved words `n` places further up,
with the wrap bounds and the program counter moved by `n` too. Then one execution cycle (`SM.tick`)
does what it does in the original machine, with the program counter moved by `n`: the same
registers, FIFOs, shared pins, interrupt flags, stalls and delays. There are two premises, both
about the instruction that is executed in this cycle:

* it doesn't load the program counter from data (`Op.pcFromData`: `out pc` and `mov pc`),
* and if it didn't come from program memory (but from `out exec`, `mov exec` or a host write to
  SMn_INSTR), it isn't a `jmp`.

`Firmware.relocatable` checks the first premise for every word of a program, and the firmware JSON
has the answer as `"relocatable"` next to `"origin"`. We ship programs of both kinds. The USB
transmitter can't be moved (`usbTx_fixed_origin`), because its two-bit codes are jump targets. The
I2C controller can (`i2c_relocatable`): it executes instructions from the FIFO, but the host only
sends it `set`.

This is about one cycle of one machine, proved by going through the cases, with no axiom but
`propext` and `Quot.sound`. We don't prove here that a program counter stays inside its program, or
that `Firmware.at` loads exactly the moved memory, so it doesn't say anything yet about a whole run
of the chip. The scenarios that load one program above another (`uart_duplex`, `spi_link`, `usb`,
`i2c_sniff`, `edges_uart`) try it on the Verilog.
-/

namespace Corollary.Proofs

open Programs

/-- The settings with the wrap bounds moved up by `k`. -/
def movedCfg (cfg : SMConfig) (k : BitVec 5) : SMConfig :=
  { cfg with exec := { cfg.exec with wrapBottom := cfg.exec.wrapBottom + k
                                     wrapTop := cfg.exec.wrapTop + k } }

/-- The machine with its program counter moved up by `k`. -/
def movedState (s : SMState) (k : BitVec 5) : SMState := { s with pc := s.pc + k }

/-- The program memory with every word relocated and stored `n` places further up, modulo 32. -/
def movedEnv (env : SMEnv) (n : Nat) : SMEnv :=
  { env with imem := fun a => relocate n (env.imem (a - BitVec.ofNat 5 n)) }

/-- The operation is a `jmp`. -/
def isJmp : Op → Bool
  | .jmp .. => true
  | _ => false

/-- The operation is a `pull`, which looks after the FIFO itself, so autopull keeps out of it. -/
def isPull : Op → Bool
  | .pull .. => true
  | _ => false

/-- An operation with the target of a `jmp` moved up by `k`. -/
def movedOp (k : BitVec 5) : Op → Op
  | .jmp c a => .jmp c (a + k)
  | op => op

/-- An operation that isn't a `jmp` stays the same when it's moved. -/
theorem movedOp_of_not_jmp (k : BitVec 5) (op : Op) (h : isJmp op = false) : movedOp k op = op := by
  cases op <;> first | rfl | simp [isJmp] at h

/-- Moving an operation doesn't turn anything into a `pull`, or a `pull` into something else. -/
theorem isPull_movedOp (k : BitVec 5) (op : Op) : isPull (movedOp k op) = isPull op := by
  cases op <;> rfl

/-- Decode a relocated word and you get the same instruction with its jump target moved. -/
theorem decode_relocate (n : Nat) (w : BitVec 16) :
    decode (relocate n w) = { ds := (decode w).ds, op := movedOp (BitVec.ofNat 5 n) (decode w).op } := by
  unfold relocate
  generalize h : decode w = i
  obtain ⟨ds, op⟩ := i
  cases op <;> simp [decode_encode, h, movedOp]

/-- What an instruction did, with the program counter and the jump target moved up by `k`. -/
def mv (k : BitVec 5) (r : ExecResult) : ExecResult :=
  { r with s := movedState r.s k, jumpTo := r.jumpTo.map (· + k) }

set_option linter.unusedSimpArgs false in
/-- An operation that doesn't load the program counter from data does the same at the new address,
with the program counter and the jump target moved. -/
theorem execOp_moved (cfg : SMConfig) (smId : Nat) (env : SMEnv) (sh : Shared) (s : SMState)
    (k : BitVec 5) (n : Nat) (op : Op) (hop : op.pcFromData = false) :
    execOp (movedCfg cfg k) smId (movedEnv env n) sh (movedState s k) (movedOp k op) =
      mv k (execOp cfg smId env sh s op) := by
  cases op with
  | jmp c a =>
      cases c <;> simp only [movedOp, execOp, execJmp, movedCfg, movedEnv, movedState, mv,
        apply_ite (Option.map (· + k)), Option.map_some, Option.map_none] <;> rfl
  | wait pol src idx =>
      cases src <;> simp only [movedOp, execOp, execWait, apply_ite (mv k), movedCfg, movedEnv, movedState] <;>
        simp only [mv, movedState] <;> rfl
  | in_ src count =>
      simp only [movedOp, execOp, execIn, apply_ite (mv k), movedCfg, movedEnv, movedState] <;>
        simp only [mv, movedState] <;> rfl
  | out dst count =>
      cases dst <;> first
        | (simp [Op.pcFromData] at hop; done)
        | (simp only [movedOp, execOp, execOut, apply_ite (mv k), movedCfg, movedEnv, movedState] <;>
            simp only [mv, movedState] <;> rfl)
  | push f b low =>
      simp only [movedOp, execOp, execPush, apply_ite (mv k), movedCfg, movedEnv, movedState] <;>
        simp only [mv, movedState] <;> rfl
  | pull e b low =>
      simp only [movedOp, execOp, execPull, apply_ite (mv k), movedCfg, movedEnv, movedState] <;>
        simp only [mv, movedState] <;> rfl
  | mov dst o src =>
      cases dst <;> first
        | (simp [Op.pcFromData] at hop; done)
        | (simp only [movedOp, execOp, execMov, apply_ite (mv k), movedCfg, movedEnv, movedState] <;>
            simp only [mv, movedState] <;> rfl)
  | irq h c w idx =>
      simp only [movedOp, execOp, execIrq, apply_ite (mv k), movedCfg, movedEnv, movedState] <;>
        simp only [mv, movedState] <;> rfl
  | set dst data =>
      cases dst <;> simp only [movedOp, execOp, execSet, apply_ite (mv k), movedCfg, movedEnv, movedState] <;>
        simp only [mv, movedState] <;> rfl

/-- Autopull doesn't care where the program is. -/
theorem autopullRefill_moved (cfg : SMConfig) (s : SMState) (k : BitVec 5) :
    autopullRefill (movedCfg cfg k) (movedState s k) = movedState (autopullRefill cfg s) k := by
  simp only [autopullRefill, apply_ite (fun s => movedState s k)]
  rfl

/-- Going to the next instruction and moving can be done in either order, wrap included. -/
theorem pc_moved (pc wt wb k : BitVec 5) :
    (if pc + k = wt + k then wb + k else pc + k + 1) = (if pc = wt then wb else pc + 1) + k := by
  have h1 : (pc + k = wt + k) ↔ (pc = wt) := by constructor <;> intro h <;> bv_omega
  have h2 : pc + k + 1 = pc + 1 + k := by bv_omega
  simp only [h1, h2]
  split <;> rfl

/-- The moved machine executes the same instruction with its jump target moved, as long as an
instruction that comes from `out exec`, `mov exec` or the host is not a `jmp`. -/
theorem currentWord_moved (env : SMEnv) (s : SMState) (n : Nat)
    (hx : s.execPending.isSome → isJmp (decode (s.currentWord env)).op = false) :
    decode ((movedState s (BitVec.ofNat 5 n)).currentWord (movedEnv env n)) =
      { ds := (decode (s.currentWord env)).ds
        op := movedOp (BitVec.ofNat 5 n) (decode (s.currentWord env)).op } := by
  unfold SMState.currentWord at *
  simp only [movedState, movedEnv]
  cases h : s.execPending with
  | none =>
      have : s.pc + BitVec.ofNat 5 n - BitVec.ofNat 5 n = s.pc := by bv_omega
      simp only [this, decode_relocate]
  | some w =>
      simp only [h, Option.isSome_some, forall_const] at hx
      simp only [movedOp_of_not_jmp _ _ hx]

/-- The end of `SM.tick`: stall, or go to the next instruction and load the delay. -/
def tickTail (cfg : SMConfig) (s : SMState) (split : DsSplit) (r : ExecResult) : SMState × Shared :=
  if r.stalled then ({ r.s with stalled := true }, r.sh)
  else
    let pcNext : BitVec 5 :=
      match r.jumpTo with
      | some t => t
      | none =>
          if s.execPending.isSome then s.pc
          else if s.pc = cfg.exec.wrapTop then cfg.exec.wrapBottom else s.pc + 1
    ({ r.s with
        pc := pcNext
        delay := if s.hostExec ∨ r.execNext.isSome then 0 else split.delay
        execPending := r.execNext
        hostExec := false
        irqSetDone := false
        stalled := false }, r.sh)

/-- `SM.tick` when there's no delay left to wait for: decode, autopull, execute, side-set,
`tickTail`. -/
def tickBody (cfg : SMConfig) (smId : Nat) (env : SMEnv) (sh : Shared) (s : SMState) :
    SMState × Shared :=
  let i := decode (s.currentWord env)
  let split := splitDs cfg i.ds
  let s1 := if isPull i.op then s else autopullRefill cfg s
  let r := execOp cfg smId env sh s1 i.op
  tickTail cfg s1 split { r with sh := applySideSet cfg split r.sh }

/-- `SM.tick` either counts down a delay or does `tickBody`. This only gives the two halves of the
definition a name. -/
theorem tick_eq (cfg : SMConfig) (smId : Nat) (env : SMEnv) (sh : Shared) (s : SMState) :
    SM.tick cfg smId env sh s =
      if s.delay > 0 ∧ ¬ s.hostExec then ({ s with delay := s.delay - 1 }, sh)
      else tickBody cfg smId env sh s := by
  unfold SM.tick tickBody tickTail isPull
  rfl

/-- The end of the cycle is the same for the moved machine. -/
theorem tickTail_moved (cfg : SMConfig) (s : SMState) (split : DsSplit) (r : ExecResult)
    (k : BitVec 5) :
    tickTail (movedCfg cfg k) (movedState s k) split (mv k r) =
      (movedState (tickTail cfg s split r).1 k, (tickTail cfg s split r).2) := by
  unfold tickTail
  by_cases hs : r.stalled = true
  · simp only [mv, movedState, hs, ↓reduceIte]
  · simp only [mv, movedState, movedCfg, hs, ↓reduceIte, Bool.false_eq_true]
    cases hj : r.jumpTo with
    | some t => simp only [Option.map_some]
    | none =>
        simp only [Option.map_none]
        by_cases hf : s.execPending.isSome = true
        · simp only [hf, ↓reduceIte]
        · simp only [hf, ↓reduceIte, Bool.false_eq_true]
          congr 2
          exact pc_moved _ _ _ _

/-- **A program that has moved does the same thing.** One execution cycle of a machine whose program
sits `n` words further up, with the wrap bounds and the program counter moved by `n`, is the cycle
of the original machine with the program counter moved by `n`: the same registers, FIFOs, pins and
interrupts. The premises are that the instruction doesn't load the program counter from data, and
that it isn't a `jmp` if it came from `out exec`, `mov exec` or the host. It holds for every
configuration, state and instruction word. -/
theorem tick_moved (cfg : SMConfig) (smId : Nat) (env : SMEnv) (sh : Shared) (s : SMState) (n : Nat)
    (hop : (decode (s.currentWord env)).op.pcFromData = false)
    (hx : s.execPending.isSome → isJmp (decode (s.currentWord env)).op = false) :
    SM.tick (movedCfg cfg (BitVec.ofNat 5 n)) smId (movedEnv env n) sh (movedState s (BitVec.ofNat 5 n)) =
      (movedState (SM.tick cfg smId env sh s).1 (BitVec.ofNat 5 n), (SM.tick cfg smId env sh s).2) := by
  generalize hk : BitVec.ofNat 5 n = k
  have hw := currentWord_moved env s n hx
  rw [hk] at hw
  rw [tick_eq, tick_eq]
  by_cases hd : s.delay > 0 ∧ ¬ s.hostExec = true
  · have hm : (movedState s k).delay > 0 ∧ ¬ (movedState s k).hostExec = true := hd
    simp only [hd, hm]
    rfl
  · have hm : ¬ ((movedState s k).delay > 0 ∧ ¬ (movedState s k).hostExec = true) := hd
    simp only [hd, hm, ↓reduceIte]
    unfold tickBody
    simp only [hw, isPull_movedOp]
    have hs : (if isPull (decode (s.currentWord env)).op = true then movedState s k
          else autopullRefill (movedCfg cfg k) (movedState s k)) =
        movedState (if isPull (decode (s.currentWord env)).op = true then s else autopullRefill cfg s) k := by
      split <;> simp only [autopullRefill_moved]
    rw [hs, execOp_moved _ _ _ _ _ _ _ _ hop]
    exact tickTail_moved cfg (if isPull (decode (s.currentWord env)).op = true then s else autopullRefill cfg s)
      (splitDs cfg (decode (s.currentWord env)).ds)
      { execOp cfg smId env sh
          (if isPull (decode (s.currentWord env)).op = true then s else autopullRefill cfg s)
          (decode (s.currentWord env)).op with
        sh := applySideSet cfg (splitDs cfg (decode (s.currentWord env)).ds)
          (execOp cfg smId env sh
            (if isPull (decode (s.currentWord env)).op = true then s else autopullRefill cfg s)
            (decode (s.currentWord env)).op).sh } k

/-! ## The shipped programs -/

/-- The USB transmitter takes jump targets from the FIFO (`out pc, 2`), so it only runs at the
address that it was built for. -/
theorem usbTx_fixed_origin : usbTx.relocatable = false := by decide

/-- The I2C controller has no `out pc` and no `mov pc`. It executes words from the FIFO with
`out exec`, and the host sends it only `set` that way. -/
theorem i2c_relocatable : (i2c 1).relocatable = true := by decide

end Corollary.Proofs
