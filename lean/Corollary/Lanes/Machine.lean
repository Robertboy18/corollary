import Corollary.Chip
import Corollary.Lanes.Pack

/-!
# A state machine per lane

`Mach` is a state machine in `n` lanes at once (`Corollary.Lanes.Pack` says what a lane is). The
registers that hold data are packed numbers. Everything that steers the machine, such as the program
counter, the counters, the flags and how full the FIFOs are, is there only once and holds for all
lanes. `Mach.at s a` is the machine in lane `a`.

`tick` is one execution cycle. That works as long as the data doesn't decide where the program goes.
When it does (`jmp` on a register or a pin, `wait` on a pin, `out` or `mov` to the program counter
or to `exec`), `tick` asks: it returns a `Query` and a function of the answer. The theorem to look
at is `tick_at`: in every lane that gives this answer the result is `SM.tick` of that lane, for
every program, configuration and state.
-/

namespace Corollary.Lanes

/-- One state machine in every lane: `SMState` with packed data registers. -/
structure Mach where
  pc : BitVec 5
  x : Nat
  y : Nat
  isr : Nat
  osr : Nat
  isrCnt : Nat
  osrCnt : Nat
  delay : Nat
  execPending : Option (BitVec 16)
  hostExec : Bool
  irqSetDone : Bool
  stalled : Bool
  tx : List Nat
  rx : List Nat
  divCount : Nat
  crc : Nat
  txOver : Bool
  rxUnder : Bool
  rxStall : Bool
  txStall : Bool

/-- The shared pins and interrupt flags in every lane. -/
structure Pins where
  out : Nat
  dir : Nat
  irq : BitVec 8

/-- The machine in lane `a`. -/
def Mach.at (s : Mach) (a : Nat) : SMState :=
  { pc := s.pc, x := get 32 s.x a, y := get 32 s.y a, isr := get 32 s.isr a, osr := get 32 s.osr a
    isrCnt := s.isrCnt, osrCnt := s.osrCnt, delay := s.delay, execPending := s.execPending
    hostExec := s.hostExec, irqSetDone := s.irqSetDone, stalled := s.stalled
    tx := ⟨s.tx.map (get 32 · a)⟩, rx := ⟨s.rx.map (get 32 · a)⟩, divCount := s.divCount
    crc := get 32 s.crc a, txOver := s.txOver, rxUnder := s.rxUnder, rxStall := s.rxStall
    txStall := s.txStall }

/-- The shared state in lane `a`. -/
def Pins.at (p : Pins) (a : Nat) : Shared :=
  { pinsOut := get 32 p.out a, pinsDir := get 32 p.dir a, irq := p.irq }

/-- The machine `s` in every lane. `u` is the number with a one in each lane (`ones n`). -/
def Mach.of (u : Nat) (s : SMState) : Mach :=
  { pc := s.pc, x := rep u s.x, y := rep u s.y, isr := rep u s.isr, osr := rep u s.osr
    isrCnt := s.isrCnt, osrCnt := s.osrCnt, delay := s.delay, execPending := s.execPending
    hostExec := s.hostExec, irqSetDone := s.irqSetDone, stalled := s.stalled
    tx := s.tx.data.map (rep u), rx := s.rx.data.map (rep u), divCount := s.divCount
    crc := rep u s.crc, txOver := s.txOver, rxUnder := s.rxUnder, rxStall := s.rxStall
    txStall := s.txStall }

/-- The shared state `p` in every lane. `u` is the number with a one in each lane (`ones n`). -/
def Pins.of (u : Nat) (p : Shared) : Pins :=
  { out := rep u p.pinsOut, dir := rep u p.pinsDir, irq := p.irq }

/-! ## Questions about the data -/

/-- What a program needs to know about the data before it's clear where it goes. -/
inductive Query where
  | none
  /-- A truth value in every lane, `flag L`. -/
  | flag (L : Nat)
  /-- A word in every lane. -/
  | word (X : Nat)

/-- Lane `a` answers the question with the truth value `b` or the word `v`. -/
def Query.Holds : Query → Nat → Bool → Word → Prop
  | .none, _, _, _ => True
  | .flag L, a, b, _ => Corollary.Lanes.flag L a = b
  | .word X, a, _, v => get 32 X a = v

/-! ## Register operations -/

/-- `writePins` in every lane. -/
def writePins (u : Nat) (base : BitVec 5) (count : Nat) (value pins : Nat) : Nat :=
  let mask := (lowMask count).rotateLeft base.toNat
  (pins &&& rep u (~~~mask)) ||| (rotl u value base.toNat &&& rep u mask)

/-- The pin group written by `out pins` and `mov pins`, in every lane. -/
def writeOutPins (u : Nat) (cfg : SMConfig) (v pins : Nat) : Nat :=
  writePins u cfg.pins.outBase (min cfg.pins.outCount.toNat 32) v pins

/-- The pin group written by `set pins`, in every lane. -/
def writeSetPins (u : Nat) (cfg : SMConfig) (v pins : Nat) : Nat :=
  writePins u cfg.pins.setBase (min cfg.pins.setCount.toNat 5) v pins

/-- `shiftIn` in every lane. -/
def shiftIn (u : Nat) (right : Bool) (isr : Nat) (n : Nat) (v : Nat) : Nat :=
  if right then shr u isr n ||| shl u v (32 - n)
  else shl u isr n ||| (v &&& rep u (lowMask n))

/-- `shiftOut` in every lane. -/
def shiftOut (u : Nat) (right : Bool) (osr : Nat) (n : Nat) : Nat × Nat :=
  if right then (osr &&& rep u (lowMask n), shr u osr n)
  else (shr u osr (32 - n), shl u osr n)

/-- `crcFeed` in every lane, the input bit being the lowest bit of `v`. -/
def crcFeed (u : Nat) (cfg : SMConfig) (enabled : Bool) (n : Nat) (v crc : Nat) : Nat :=
  if enabled ∧ n = 1 then
    if cfg.shift.crcRight then shr u crc 1 ^^^ fill u (crc ^^^ v) cfg.crcPoly.toNat
    else shl u crc 1 ^^^ fill u ((crc >>> 31) ^^^ v) cfg.crcPoly.toNat
  else crc

/-! ## Instructions -/

/-- What an instruction did, in every lane (`ExecResult`). -/
structure Res where
  s : Mach
  sh : Pins
  stalled : Bool := false
  jumpTo : Option (BitVec 5) := none
  execNext : Option (BitVec 16) := none

/-- The result in lane `a`. -/
def Res.at (r : Res) (a : Nat) : ExecResult :=
  { s := r.s.at a, sh := r.sh.at a, stalled := r.stalled, jumpTo := r.jumpTo, execNext := r.execNext }

/-- `inPins` in every lane. `view` is the pins as programs see them. -/
def inPins (u : Nat) (cfg : SMConfig) (view : Nat) : Nat := rotr u view cfg.pins.inBase.toNat

/-- What a `jmp` needs to know: whether the register that it tests isn't zero, whether X and Y
differ, or the level of the jump pin. -/
def jmpQuery (u : Nat) (cfg : SMConfig) (view : Nat) (s : Mach) : JmpCond → Query
  | .notX | .decX => .flag (nz u s.x)
  | .notY | .decY => .flag (nz u s.y)
  | .xNeY => .flag (nz u (s.x ^^^ s.y))
  | .pin => .flag (view >>> (cfg.exec.jmpPin.toNat % 32))
  | .always | .notOsre => .none

/-- `jmp` in every lane, `b` being the answer to its question. -/
def execJmp (u : Nat) (cfg : SMConfig) (sh : Pins) (s : Mach) (cond : JmpCond) (addr : BitVec 5)
    (b : Bool) : Res :=
  let jump (s : Mach) (taken : Bool) : Res :=
    { s := s, sh := sh, jumpTo := if taken then some addr else none }
  match cond with
  | .always => jump s true
  | .notX => jump s (!b)
  | .decX => jump { s with x := dec u s.x } b
  | .notY => jump s (!b)
  | .decY => jump { s with y := dec u s.y } b
  | .xNeY => jump s b
  | .pin => jump s b
  | .notOsre => jump s (decide (s.osrCnt < thresh cfg.shift.pullThresh))

/-- What a `wait` on a pin needs to know: the level of the pin. -/
def waitQuery (cfg : SMConfig) (view : Nat) (idx : BitVec 5) : WaitSrc → Query
  | .gpio => .flag (view >>> (idx.toNat % 32))
  | .pin => .flag (view >>> ((cfg.pins.inBase.toNat + idx.toNat) % 32))
  | .irq | .reserved3 => .none

/-- `wait` in every lane, `b` being the level of the pin. -/
def execWait (smId : Nat) (sh : Pins) (s : Mach) (pol : Bool) (src : WaitSrc) (idx : BitVec 5)
    (b : Bool) : Res :=
  match src with
  | .gpio => { s := s, sh := sh, stalled := b != pol }
  | .pin => { s := s, sh := sh, stalled := b != pol }
  | .irq =>
      let k := irqIndex smId idx
      let flag := sh.irq.getLsbD k
      if flag != pol then { s := s, sh := sh, stalled := true }
      else if pol then { s := s, sh := { sh with irq := clearFlag sh.irq k } }
      else { s := s, sh := sh }
  | .reserved3 => { s := s, sh := sh }

/-- Where an `in` takes its bits from, in every lane. -/
def inSource (u : Nat) (cfg : SMConfig) (view : Nat) (s : Mach) : InSrc → Nat
  | .pins => inPins u cfg view
  | .x => s.x
  | .y => s.y
  | .null | .reserved4 | .reserved5 => 0
  | .isr => s.isr
  | .osr => s.osr

/-- `in` in every lane. -/
def execIn (u : Nat) (cfg : SMConfig) (view : Nat) (sh : Pins) (s : Mach) (src : InSrc)
    (count : BitVec 5) : Res :=
  let n := bitCount count
  let v := inSource u cfg view s src
  let isr' := shiftIn u cfg.shift.inShiftRight s.isr n v
  let cnt' := min 32 (s.isrCnt + n)
  let crc' := crcFeed u cfg cfg.shift.crcIn n v s.crc
  if cfg.shift.autopush ∧ cnt' ≥ thresh cfg.shift.pushThresh then
    if s.rx.length ≥ fifoDepth then { s := { s with rxStall := true }, sh := sh, stalled := true }
    else { s := { s with isr := 0, isrCnt := 0, rx := s.rx ++ [isr'], crc := crc' }, sh := sh }
  else { s := { s with isr := isr', isrCnt := cnt', crc := crc' }, sh := sh }

/-- The bits that an `out` takes from the output shift register. -/
def outWord (u : Nat) (cfg : SMConfig) (s : Mach) (count : BitVec 5) : Nat :=
  (shiftOut u cfg.shift.outShiftRight s.osr (bitCount count)).1

/-- `out pc` and `out exec` need to know the word that they shift out. -/
def outQuery (u : Nat) (cfg : SMConfig) (s : Mach) (count : BitVec 5) : OutDst → Query
  | .pc | .exec =>
      if cfg.shift.autopull ∧ s.osrCnt ≥ thresh cfg.shift.pullThresh then .none
      else .word (outWord u cfg s count)
  | _ => .none

/-- `out` in every lane, `w` being the word for `out pc` and `out exec`. -/
def execOut (u : Nat) (cfg : SMConfig) (sh : Pins) (s : Mach) (dst : OutDst) (count : BitVec 5)
    (w : Word) : Res :=
  let n := bitCount count
  if cfg.shift.autopull ∧ s.osrCnt ≥ thresh cfg.shift.pullThresh then
    { s := { s with txStall := true }, sh := sh, stalled := true }
  else
    let v := outWord u cfg s count
    let s := { s with osr := (shiftOut u cfg.shift.outShiftRight s.osr n).2
                      osrCnt := min 32 (s.osrCnt + n)
                      crc := crcFeed u cfg cfg.shift.crcOut n v s.crc }
    match dst with
    | .pins => { s := s, sh := { sh with out := writeOutPins u cfg v sh.out } }
    | .x => { s := { s with x := v }, sh := sh }
    | .y => { s := { s with y := v }, sh := sh }
    | .null => { s := s, sh := sh }
    | .pindirs => { s := s, sh := { sh with dir := writeOutPins u cfg v sh.dir } }
    | .pc => { s := s, sh := sh, jumpTo := some (w.extractLsb' 0 5) }
    | .isr => { s := { s with isr := v, isrCnt := n }, sh := sh }
    | .exec => { s := s, sh := sh, execNext := some (w.extractLsb' 0 16) }

/-- `push` in every lane. -/
def execPush (cfg : SMConfig) (sh : Pins) (s : Mach) (ifFull block : Bool) : Res :=
  if ifFull ∧ s.isrCnt < thresh cfg.shift.pushThresh then { s := s, sh := sh }
  else if s.rx.length ≥ fifoDepth then
    if block then { s := { s with rxStall := true }, sh := sh, stalled := true }
    else { s := { s with isr := 0, isrCnt := 0, rxStall := true }, sh := sh }
  else { s := { s with isr := 0, isrCnt := 0, rx := s.rx ++ [s.isr] }, sh := sh }

/-- `pull` in every lane. -/
def execPull (cfg : SMConfig) (sh : Pins) (s : Mach) (ifEmpty block : Bool) : Res :=
  if (ifEmpty ∨ cfg.shift.autopull) ∧ s.osrCnt < thresh cfg.shift.pullThresh then
    { s := s, sh := sh }
  else if s.tx.isEmpty then
    if block then { s := { s with txStall := true }, sh := sh, stalled := true }
    else { s := { s with osr := s.x, osrCnt := 0 }, sh := sh }
  else { s := { s with osr := s.tx.headD 0, osrCnt := 0, tx := s.tx.tail }, sh := sh }

/-- `statusValue` in every lane. -/
def statusValue (u : Nat) (cfg : SMConfig) (s : Mach) : Nat :=
  let lvl := if cfg.exec.statusSel then s.rx.length else s.tx.length
  if lvl < cfg.exec.statusN.toNat then rep u (BitVec.allOnes 32) else 0

/-- Where a `mov` takes its word from, in every lane. -/
def movSource (u : Nat) (cfg : SMConfig) (view : Nat) (s : Mach) : MovSrc → Nat
  | .pins => inPins u cfg view
  | .x => s.x
  | .y => s.y
  | .null => 0
  | .crc => s.crc
  | .status => statusValue u cfg s
  | .isr => s.isr
  | .osr => s.osr

/-- What a `mov` does to the word on the way, in every lane. -/
def movApply (u : Nat) (op : MovOp) (v : Nat) : Nat :=
  match op with
  | .none => v
  | .invert => v ^^^ rep u (BitVec.allOnes 32)
  | .reverse => rev u v
  | .reserved3 => v

/-- `mov pc` and `mov exec` need to know the word that they move. -/
def movQuery (u : Nat) (cfg : SMConfig) (view : Nat) (s : Mach) (op : MovOp) (src : MovSrc) :
    MovDst → Query
  | .pc | .exec => .word (movApply u op (movSource u cfg view s src))
  | _ => .none

/-- `mov` in every lane, `w` being the word for `mov pc` and `mov exec`. -/
def execMov (u : Nat) (cfg : SMConfig) (view : Nat) (sh : Pins) (s : Mach) (dst : MovDst)
    (op : MovOp) (src : MovSrc) (w : Word) : Res :=
  let v := movApply u op (movSource u cfg view s src)
  match dst with
  | .pins => { s := s, sh := { sh with out := writeOutPins u cfg v sh.out } }
  | .x => { s := { s with x := v }, sh := sh }
  | .y => { s := { s with y := v }, sh := sh }
  | .crc => { s := { s with crc := v }, sh := sh }
  | .exec => { s := s, sh := sh, execNext := some (w.extractLsb' 0 16) }
  | .pc => { s := s, sh := sh, jumpTo := some (w.extractLsb' 0 5) }
  | .isr => { s := { s with isr := v, isrCnt := 0 }, sh := sh }
  | .osr => { s := { s with osr := v, osrCnt := 0 }, sh := sh }

/-- `irq` in every lane. -/
def execIrq (smId : Nat) (sh : Pins) (s : Mach) (clear wait : Bool) (idx : BitVec 5) : Res :=
  let k := irqIndex smId idx
  if clear then { s := s, sh := { sh with irq := clearFlag sh.irq k } }
  else if wait then
    if s.irqSetDone then
      if sh.irq.getLsbD k then { s := s, sh := sh, stalled := true }
      else { s := s, sh := sh }
    else
      { s := { s with irqSetDone := true }, sh := { sh with irq := setFlag sh.irq k },
        stalled := true }
  else { s := s, sh := { sh with irq := setFlag sh.irq k } }

/-- `set` in every lane. -/
def execSet (u : Nat) (cfg : SMConfig) (sh : Pins) (s : Mach) (dst : SetDst) (data : BitVec 5) :
    Res :=
  let v : Nat := rep u (data.setWidth 32)
  match dst with
  | .pins => { s := s, sh := { sh with out := writeSetPins u cfg v sh.out } }
  | .x => { s := { s with x := v }, sh := sh }
  | .y => { s := { s with y := v }, sh := sh }
  | .pindirs => { s := s, sh := { sh with dir := writeSetPins u cfg v sh.dir } }
  | _ => { s := s, sh := sh }

/-- The question that an operation asks before it's executed. -/
def opQuery (u : Nat) (cfg : SMConfig) (view : Nat) (s : Mach) : Op → Query
  | .jmp cond _ => jmpQuery u cfg view s cond
  | .wait _ src idx => waitQuery cfg view idx src
  | .out dst count => outQuery u cfg s count dst
  | .mov dst op src => movQuery u cfg view s op src dst
  | _ => .none

/-- Try one decoded operation, given the answer to its question. -/
def execOp (u : Nat) (cfg : SMConfig) (smId : Nat) (view : Nat) (sh : Pins) (s : Mach) (b : Bool)
    (w : Word) : Op → Res
  | .jmp cond addr => execJmp u cfg sh s cond addr b
  | .wait pol src idx => execWait smId sh s pol src idx b
  | .in_ src count => execIn u cfg view sh s src count
  | .out dst count => execOut u cfg sh s dst count w
  | .push ifFull block _ => execPush cfg sh s ifFull block
  | .pull ifEmpty block _ => execPull cfg sh s ifEmpty block
  | .mov dst op src => execMov u cfg view sh s dst op src w
  | .irq _ clear wait idx => execIrq smId sh s clear wait idx
  | .set dst data => execSet u cfg sh s dst data

/-- `applySideSet` in every lane. -/
def applySideSet (u : Nat) (cfg : SMConfig) (split : DsSplit) (sh : Pins) : Pins :=
  let count := min cfg.pins.sidesetCount.toNat 5
  if split.sideEnable ∧ count > 0 then
    let v := rep u (split.sideData.setWidth 32)
    if cfg.exec.sidePindir then { sh with dir := writePins u cfg.pins.sidesetBase count v sh.dir }
    else { sh with out := writePins u cfg.pins.sidesetBase count v sh.out }
  else sh

/-- `autopullRefill` in every lane. -/
def refill (cfg : SMConfig) (s : Mach) : Mach :=
  if cfg.shift.autopull ∧ s.osrCnt ≥ thresh cfg.shift.pullThresh ∧ ¬ s.tx.isEmpty then
    { s with osr := s.tx.headD 0, osrCnt := 0, tx := s.tx.tail }
  else s

/-- One execution cycle in every lane: the question that it asks, and the result for an answer.
`fetch` is the program memory, already decoded. -/
def tick (u : Nat) (cfg : SMConfig) (smId : Nat) (view : Nat) (fetch : BitVec 5 → Instr) (sh : Pins)
    (s : Mach) : Query × (Bool → Word → Mach × Pins) :=
  if s.delay > 0 ∧ ¬ s.hostExec then (.none, fun _ _ => ({ s with delay := s.delay - 1 }, sh))
  else
    let i := match s.execPending with | some w => decode w | none => fetch s.pc
    let split := splitDs cfg i.ds
    let isPull := match i.op with | .pull .. => true | _ => false
    let s := if isPull then s else refill cfg s
    (opQuery u cfg view s i.op, fun b w =>
      let r := execOp u cfg smId view sh s b w i.op
      let r := { r with sh := applySideSet u cfg split r.sh }
      if r.stalled then ({ r.s with stalled := true }, r.sh)
      else
        let fromExec := s.execPending.isSome
        let pcNext : BitVec 5 :=
          match r.jumpTo with
          | some t => t
          | none =>
              if fromExec then s.pc
              else if s.pc = cfg.exec.wrapTop then cfg.exec.wrapBottom else s.pc + 1
        ({ r.s with
            pc := pcNext
            delay := if s.hostExec ∨ r.execNext.isSome then 0 else split.delay
            execPending := r.execNext
            hostExec := false
            irqSetDone := false
            stalled := false }, r.sh))

/-! ## Correctness -/

section Correct

variable {n a : Nat}

/-- In a lane, writing a group of pins is `Corollary.writePins`. -/
theorem get_writePins (ha : a < n) (base : BitVec 5) (count v p : Nat) :
    get 32 (writePins (ones n) base count v p) a =
      Corollary.writePins base count (get 32 v a) (get 32 p a) := by
  simp only [writePins, Corollary.writePins, get_or, get_and, get_rep (by decide : 32 ≤ 64) ha,
    get_rotl ha _ base.isLt]

/-- An instruction shifts at most 32 bits. -/
theorem bitCount_le (c : BitVec 5) : bitCount c ≤ 32 := by
  unfold bitCount; split
  · exact Nat.le_refl _
  · have := c.isLt; omega

/-- In a lane, shifting in is `Corollary.shiftIn`. -/
theorem get_shiftIn (ha : a < n) (right : Bool) (isr : Nat) {k : Nat} (hk : k ≤ 32) (v : Nat) :
    get 32 (shiftIn (ones n) right isr k v) a =
      Corollary.shiftIn right (get 32 isr a) k (get 32 v a) := by
  cases right <;>
    simp [shiftIn, Corollary.shiftIn, get_shr ha _ hk, get_shl ha _ hk, get_shl ha _ (Nat.sub_le 32 k),
      get_rep (by decide : 32 ≤ 64) ha]

/-- In a lane, shifting out is `Corollary.shiftOut`. -/
theorem get_shiftOut (ha : a < n) (right : Bool) (osr : Nat) {k : Nat} (hk : k ≤ 32) :
    (get 32 (shiftOut (ones n) right osr k).1 a, get 32 (shiftOut (ones n) right osr k).2 a) =
      Corollary.shiftOut right (get 32 osr a) k := by
  cases right <;>
    simp [shiftOut, Corollary.shiftOut, get_shr ha _ hk, get_shl ha _ hk, get_shr ha _ (Nat.sub_le 32 k),
      get_rep (by decide : 32 ≤ 64) ha]

/-- In a lane, one step of the CRC is `Corollary.crcFeed`. -/
theorem get_crcFeed (ha : a < n) (cfg : SMConfig) (en : Bool) (k v crc : Nat) :
    get 32 (crcFeed (ones n) cfg en k v crc) a =
      Corollary.crcFeed cfg en k ((get 32 v a).getLsbD 0) (get 32 crc a) := by
  have hp : cfg.crcPoly.toNat < 2 ^ 64 := by have := cfg.crcPoly.isLt; omega
  unfold crcFeed Corollary.crcFeed
  split
  · unfold crcStep
    cases cfg.shift.crcRight
    · simp only [Bool.false_eq_true, ite_false]
      rw [get_xor, get_shl ha _ (by decide : 1 ≤ 32), get_fill (by decide : 32 ≤ 64) hp ha, flag_xor,
        flag_shiftRight (by decide : 31 < 32), flag_eq_get (by decide : 0 < 32) v,
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · simp only [ite_true]
      rw [get_xor, get_shr ha _ (by decide : 1 ≤ 32), get_fill (by decide : 32 ≤ 64) hp ha, flag_xor,
        flag_eq_get (by decide : 0 < 32) v, flag_eq_get (by decide : 0 < 32) crc,
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rfl

/-- In a lane that gives the answer, `jmp` does what it does in the model. -/
theorem execJmp_at (ha : a < n) (cfg : SMConfig) (view : Nat) (sh : Pins) (s : Mach)
    (cond : JmpCond) (addr : BitVec 5) {b : Bool} {w : Word}
    (h : (jmpQuery (ones n) cfg view s cond).Holds a b w) (im : BitVec 5 → BitVec 16) :
    (execJmp (ones n) cfg sh s cond addr b).at a =
      Corollary.execJmp cfg ⟨get 32 view a, im⟩ (sh.at a) (s.at a) cond addr := by
  cases cond with
  | always => rfl
  | notX =>
      simp only [jmpQuery, Query.Holds, flag_nz ha] at h
      subst h
      by_cases hx : get 32 s.x a = 0#32 <;> simp [execJmp, Corollary.execJmp, Res.at, Mach.at, hx]
  | decX =>
      simp only [jmpQuery, Query.Holds, flag_nz ha] at h
      subst h
      simp [execJmp, Corollary.execJmp, Res.at, Mach.at, get_dec ha]
  | notY =>
      simp only [jmpQuery, Query.Holds, flag_nz ha] at h
      subst h
      by_cases hy : get 32 s.y a = 0#32 <;> simp [execJmp, Corollary.execJmp, Res.at, Mach.at, hy]
  | decY =>
      simp only [jmpQuery, Query.Holds, flag_nz ha] at h
      subst h
      simp [execJmp, Corollary.execJmp, Res.at, Mach.at, get_dec ha]
  | xNeY =>
      simp only [jmpQuery, Query.Holds, flag_nz ha] at h
      subst h
      simp [execJmp, Corollary.execJmp, Res.at, Mach.at]
  | pin =>
      simp only [jmpQuery, Query.Holds, flag_shiftRight (Nat.mod_lt _ (by decide) : _ < 32)] at h
      subst h
      rfl
  | notOsre => rfl

/-- In a lane that gives the answer, `wait` does what it does in the model. -/
theorem execWait_at (cfg : SMConfig) (smId : Nat) (view : Nat) (sh : Pins) (s : Mach) (pol : Bool)
    (src : WaitSrc) (idx : BitVec 5) {b : Bool} {w : Word}
    (h : (waitQuery cfg view idx src).Holds a b w) (im : BitVec 5 → BitVec 16) :
    (execWait smId sh s pol src idx b).at a =
      Corollary.execWait cfg smId ⟨get 32 view a, im⟩ (sh.at a) (s.at a) pol src idx := by
  cases src with
  | gpio =>
      simp only [waitQuery, Query.Holds, flag_shiftRight (Nat.mod_lt _ (by decide) : _ < 32)] at h
      subst h
      rfl
  | pin =>
      simp only [waitQuery, Query.Holds, flag_shiftRight (Nat.mod_lt _ (by decide) : _ < 32)] at h
      subst h
      rfl
  | irq =>
      have e : (sh.at a).irq = sh.irq := rfl
      simp only [execWait, Corollary.execWait, e]
      split
      · rfl
      · split <;> rfl
  | reserved3 => rfl

/-- In a lane, `in` takes the same word as in the model. -/
theorem inSource_at (ha : a < n) (cfg : SMConfig) (view : Nat) (s : Mach) (src : InSrc)
    (im : BitVec 5 → BitVec 16) :
    get 32 (inSource (ones n) cfg view s src) a =
      Corollary.inSource cfg ⟨get 32 view a, im⟩ (s.at a) src := by
  cases src <;> first | rfl | exact get_zero 32 a | exact get_rotr ha _ cfg.pins.inBase.isLt

/-- In a lane, `in` does what it does in the model. -/
theorem execIn_at (ha : a < n) (cfg : SMConfig) (view : Nat) (sh : Pins) (s : Mach) (src : InSrc)
    (count : BitVec 5) (im : BitVec 5 → BitVec 16) :
    (execIn (ones n) cfg view sh s src count).at a =
      Corollary.execIn cfg ⟨get 32 view a, im⟩ (sh.at a) (s.at a) src count := by
  have hv := inSource_at ha cfg view s src im
  have hi := get_shiftIn ha cfg.shift.inShiftRight s.isr (bitCount_le count)
    (inSource (ones n) cfg view s src)
  have hc := get_crcFeed ha cfg cfg.shift.crcIn (bitCount count)
    (inSource (ones n) cfg view s src) s.crc
  rw [hv] at hi hc
  simp only [execIn, Corollary.execIn, Fifo.isFull, Mach.at, List.length_map]
  simp only [Mach.at] at hi hc
  split
  · by_cases hf : s.rx.length ≥ fifoDepth
    · simp [hf, Res.at, Mach.at]
    · simp [hf, Res.at, Mach.at, Fifo.push, hi, hc]
  · simp [Res.at, Mach.at, hi, hc]

/-- In a lane, `out` takes the same bits as in the model. -/
theorem outWord_at (ha : a < n) (cfg : SMConfig) (s : Mach) (count : BitVec 5) :
    get 32 (outWord (ones n) cfg s count) a =
      (Corollary.shiftOut cfg.shift.outShiftRight (get 32 s.osr a) (bitCount count)).1 :=
  congrArg Prod.fst (get_shiftOut ha cfg.shift.outShiftRight s.osr (bitCount_le count))

/-- In a lane, `out pins` writes the same pins as in the model. -/
theorem get_writeOutPins (ha : a < n) (cfg : SMConfig) (v p : Nat) :
    get 32 (writeOutPins (ones n) cfg v p) a =
      Corollary.writeOutPins cfg (get 32 v a) (get 32 p a) := get_writePins ha _ _ _ _

/-- In a lane, `set pins` writes the same pins as in the model. -/
theorem get_writeSetPins (ha : a < n) (cfg : SMConfig) (v p : Nat) :
    get 32 (writeSetPins (ones n) cfg v p) a =
      Corollary.writeSetPins cfg (get 32 v a) (get 32 p a) := get_writePins ha _ _ _ _

/-- In a lane that gives the answer, `out` does what it does in the model. -/
theorem execOut_at (ha : a < n) (cfg : SMConfig) (sh : Pins) (s : Mach) (dst : OutDst)
    (count : BitVec 5) {b : Bool} {w : Word} (h : (outQuery (ones n) cfg s count dst).Holds a b w) :
    (execOut (ones n) cfg sh s dst count w).at a =
      Corollary.execOut cfg (sh.at a) (s.at a) dst count := by
  have hv := outWord_at ha cfg s count
  have ho := congrArg Prod.snd (get_shiftOut ha cfg.shift.outShiftRight s.osr (bitCount_le count))
  have hc := get_crcFeed ha cfg cfg.shift.crcOut (bitCount count) (outWord (ones n) cfg s count) s.crc
  simp only at ho
  rw [hv] at hc
  by_cases hs : cfg.shift.autopull ∧ s.osrCnt ≥ thresh cfg.shift.pullThresh
  · have hs' : cfg.shift.autopull ∧ (s.at a).osrCnt ≥ thresh cfg.shift.pullThresh := hs
    simp only [execOut, Corollary.execOut, hs, hs']
    rfl
  · have hs' : ¬ (cfg.shift.autopull ∧ (s.at a).osrCnt ≥ thresh cfg.shift.pullThresh) := hs
    simp only [outQuery, hs, ite_false] at h
    simp only [execOut, Corollary.execOut, hs, hs', ite_false]
    cases dst with
    | pc | exec =>
        simp only [Res.at, Mach.at, Pins.at, ho, hc, ← hv, show get 32 _ a = w from h]
    | _ => simp only [Res.at, Mach.at, Pins.at, hv, ho, hc, get_writeOutPins ha]

/-- In a lane, `push` does what it does in the model. -/
theorem execPush_at (cfg : SMConfig) (sh : Pins) (s : Mach) (ifFull block : Bool) :
    (execPush cfg sh s ifFull block).at a = Corollary.execPush cfg (sh.at a) (s.at a) ifFull block := by
  have h1 : (s.at a).isrCnt = s.isrCnt := rfl
  have h2 : (s.at a).rx.isFull = decide (s.rx.length ≥ fifoDepth) := by
    simp [Fifo.isFull, Mach.at]
  simp only [execPush, Corollary.execPush, h1, h2, decide_eq_true_eq]
  split
  · rfl
  · split
    · cases block <;> simp [Res.at, Mach.at]
    · simp [Res.at, Mach.at, Fifo.push]

/-- The first word of a FIFO in a lane is that lane of the first packed word. -/
theorem headD_map (l : List Nat) (a : Nat) : get 32 (l.headD 0) a = (l.map (get 32 · a)).headD 0 := by
  cases l <;> simp

/-- In a lane, `pull` does what it does in the model. -/
theorem execPull_at (cfg : SMConfig) (sh : Pins) (s : Mach) (ifEmpty block : Bool) :
    (execPull cfg sh s ifEmpty block).at a = Corollary.execPull cfg (sh.at a) (s.at a) ifEmpty block := by
  have h1 : (s.at a).osrCnt = s.osrCnt := rfl
  have h2 : (s.at a).tx.isEmpty = s.tx.isEmpty := by
    simp [Fifo.isEmpty, Mach.at]
  simp only [execPull, Corollary.execPull, h1, h2]
  split
  · rfl
  · split
    · cases block <;> simp [Res.at, Mach.at]
    · simp only [Res.at, Mach.at, Fifo.peek, Fifo.drop, headD_map, List.map_tail]

/-- In a lane, `mov` takes the same word as in the model. -/
theorem movSource_at (ha : a < n) (cfg : SMConfig) (view : Nat) (s : Mach) (src : MovSrc)
    (im : BitVec 5 → BitVec 16) :
    get 32 (movSource (ones n) cfg view s src) a =
      Corollary.movSource cfg ⟨get 32 view a, im⟩ (s.at a) src := by
  cases src with
  | pins => exact get_rotr ha _ cfg.pins.inBase.isLt
  | null => exact get_zero 32 a
  | status =>
      simp only [movSource, Corollary.movSource, statusValue, Corollary.statusValue, Fifo.level, Mach.at,
        List.length_map]
      cases cfg.exec.statusSel <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
        split <;> first | exact get_rep (by decide : 32 ≤ 64) ha _ | exact get_zero 32 a
  | _ => rfl

/-- In a lane, `mov` inverts or reverses the word as in the model. -/
theorem movApply_at (ha : a < n) (op : MovOp) (v : Nat) :
    get 32 (movApply (ones n) op v) a = Corollary.movApply op (get 32 v a) := by
  cases op with
  | invert =>
      rw [movApply, get_xor, get_rep (by decide : 32 ≤ 64) ha, BitVec.xor_allOnes]
      rfl
  | reverse => exact get_rev ha v
  | _ => rfl

/-- In a lane that gives the answer, `mov` does what it does in the model. -/
theorem execMov_at (ha : a < n) (cfg : SMConfig) (view : Nat) (sh : Pins) (s : Mach) (dst : MovDst)
    (op : MovOp) (src : MovSrc) {b : Bool} {w : Word}
    (h : (movQuery (ones n) cfg view s op src dst).Holds a b w) (im : BitVec 5 → BitVec 16) :
    (execMov (ones n) cfg view sh s dst op src w).at a =
      Corollary.execMov cfg ⟨get 32 view a, im⟩ (sh.at a) (s.at a) dst op src := by
  have hv : get 32 (movApply (ones n) op (movSource (ones n) cfg view s src)) a =
      Corollary.movApply op (Corollary.movSource cfg ⟨get 32 view a, im⟩ (s.at a) src) := by
    rw [movApply_at ha, movSource_at ha]
  cases dst with
  | pc | exec =>
      simp only [execMov, Corollary.execMov, ← hv, show get 32 _ a = w from h]
      rfl
  | _ =>
      simp only [execMov, Corollary.execMov, ← hv]
      simp only [Res.at, Mach.at, Pins.at, get_writeOutPins ha]

/-- In a lane, `irq` does what it does in the model. -/
theorem execIrq_at (smId : Nat) (sh : Pins) (s : Mach) (clear wait : Bool) (idx : BitVec 5) :
    (execIrq smId sh s clear wait idx).at a =
      Corollary.execIrq smId (sh.at a) (s.at a) clear wait idx := by
  have h1 : (s.at a).irqSetDone = s.irqSetDone := rfl
  have h2 : (sh.at a).irq = sh.irq := rfl
  simp only [execIrq, Corollary.execIrq, h1, h2]
  split
  · rfl
  · split
    · split
      · split <;> rfl
      · rfl
    · rfl

/-- In a lane, `set` does what it does in the model. -/
theorem execSet_at (ha : a < n) (cfg : SMConfig) (sh : Pins) (s : Mach) (dst : SetDst)
    (data : BitVec 5) :
    (execSet (ones n) cfg sh s dst data).at a = Corollary.execSet cfg (sh.at a) (s.at a) dst data := by
  have hv := get_rep (by decide : 32 ≤ 64) ha (data.setWidth 32)
  cases dst <;> simp only [execSet, Corollary.execSet, Res.at, Mach.at, Pins.at, get_writeSetPins ha, hv]

/-- Every operation does in lane `a` what `Corollary.execOp` does there, if lane `a` gives the
answer to its question. -/
theorem execOp_at (ha : a < n) (cfg : SMConfig) (smId : Nat) (view : Nat) (sh : Pins) (s : Mach)
    (op : Op) {b : Bool} {w : Word} (h : (opQuery (ones n) cfg view s op).Holds a b w)
    (im : BitVec 5 → BitVec 16) :
    (execOp (ones n) cfg smId view sh s b w op).at a =
      Corollary.execOp cfg smId ⟨get 32 view a, im⟩ (sh.at a) (s.at a) op := by
  cases op with
  | jmp cond addr => exact execJmp_at ha cfg view sh s cond addr h im
  | wait pol src idx => exact execWait_at cfg smId view sh s pol src idx h im
  | in_ src count => exact execIn_at ha cfg view sh s src count im
  | out dst count => exact execOut_at ha cfg sh s dst count h
  | push f bl _ => exact execPush_at cfg sh s f bl
  | pull e bl _ => exact execPull_at cfg sh s e bl
  | mov dst op src => exact execMov_at ha cfg view sh s dst op src h im
  | irq _ c w idx => exact execIrq_at smId sh s c w idx
  | set dst data => exact execSet_at ha cfg sh s dst data

/-- In a lane, side-set does what it does in the model. -/
theorem applySideSet_at (ha : a < n) (cfg : SMConfig) (split : DsSplit) (sh : Pins) :
    (applySideSet (ones n) cfg split sh).at a = Corollary.applySideSet cfg split (sh.at a) := by
  have hv := get_rep (by decide : 32 ≤ 64) ha (split.sideData.setWidth 32)
  simp only [applySideSet, Corollary.applySideSet]
  split
  · split <;> simp only [Pins.at, get_writePins ha, hv]
  · rfl

/-- In a lane, autopull does what it does in the model. -/
theorem refill_at (cfg : SMConfig) (s : Mach) : (refill cfg s).at a = autopullRefill cfg (s.at a) := by
  have h1 : (s.at a).osrCnt = s.osrCnt := rfl
  have h2 : (s.at a).tx.isEmpty = s.tx.isEmpty := by simp [Fifo.isEmpty, Mach.at]
  simp only [refill, autopullRefill, h1, h2]
  split
  · simp only [Mach.at, Fifo.peek, Fifo.drop, headD_map, List.map_tail]
  · rfl

/-- **One execution cycle.** In every lane that gives the answer, the packed machine does what
`SM.tick` does, for every program, configuration and state. -/
theorem tick_at (ha : a < n) (cfg : SMConfig) (smId : Nat) (view : Nat) (im : BitVec 5 → BitVec 16)
    (sh : Pins) (s : Mach) {b : Bool} {w : Word}
    (h : (tick (ones n) cfg smId view (fun p => decode (im p)) sh s).1.Holds a b w) :
    let r := (tick (ones n) cfg smId view (fun p => decode (im p)) sh s).2 b w
    (r.1.at a, r.2.at a) = SM.tick cfg smId ⟨get 32 view a, im⟩ (sh.at a) (s.at a) := by
  have e1 : (s.at a).delay = s.delay := rfl
  have e2 : (s.at a).hostExec = s.hostExec := rfl
  by_cases hd : s.delay > 0 ∧ ¬ s.hostExec
  · simp only [tick, SM.tick, e1, e2, hd]
    rfl
  · have hw : (match s.execPending with | some w => decode w | none => decode (im s.pc)) =
        decode ((s.at a).currentWord ⟨get 32 view a, im⟩) := by
      have : (s.at a).execPending = s.execPending := rfl
      simp only [SMState.currentWord, this]
      cases s.execPending <;> rfl
    simp only [tick, SM.tick, e1, e2, hd, ite_false, hw] at h ⊢
    generalize decode ((s.at a).currentWord ⟨get 32 view a, im⟩) = i at h ⊢
    have hs : ∀ c : Bool, (if c = true then s else refill cfg s).at a =
        if c = true then s.at a else autopullRefill cfg (s.at a) := by
      intro c; cases c <;> simp [refill_at]
    rw [← hs]
    generalize (if (match i.op with | .pull .. => true | _ => false) = true then s
      else refill cfg s) = s' at h ⊢
    rw [← execOp_at ha cfg smId view sh s' i.op h im]
    generalize execOp (ones n) cfg smId view sh s' b w i.op = r
    have e3 : (r.at a).sh = r.sh.at a := rfl
    have e4 : (r.at a).stalled = r.stalled := rfl
    simp only [e3, e4, ← applySideSet_at ha]
    split
    · rfl
    · rfl

end Correct

end Corollary.Lanes
