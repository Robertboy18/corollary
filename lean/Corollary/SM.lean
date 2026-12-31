import Corollary.Config

/-!
# One state machine step

Given the current registers, settings and inputs, what changes in one step? I’ve kept the model
close to the RP2040 PIO chapter so you can compare them side by side.

`SM.tick` is one *execution cycle*. The chip calls it whenever the machine's clock divider comes
around, and right away when the host has written an instruction to execute. The Verilog in
`src/corollary_sm.sv` does the same job in hardware. `Rtl` proves that the two agree on every clock,
whatever the registers hold, as long as the FIFO pointers fit together (after a reset they always
do). The tests run the same programs on both and compare the pins on every clock.
-/

namespace Corollary

/-! ## FIFOs

The host and machine exchange words in order, oldest first. -/

/-- Words in FIFO order, oldest first. -/
structure Fifo where
  data : List Word := []
  deriving DecidableEq, Repr, Inhabited

namespace Fifo

/-- Queue length in words. -/
def level (f : Fifo) : Nat := f.data.length
/-- Is the queue empty? -/
def isEmpty (f : Fifo) : Bool := f.data.isEmpty
/-- Is the queue full? -/
def isFull (f : Fifo) : Bool := decide (f.data.length ≥ fifoDepth)

/-- Check `isFull` before appending a word. -/
def push (f : Fifo) (w : Word) : Fifo := { data := f.data ++ [w] }

/-- Oldest word, or zero if empty. -/
def peek (f : Fifo) : Word := f.data.headD 0

/-- The queue without its oldest word. -/
def drop (f : Fifo) : Fifo := { data := f.data.tail }

end Fifo

/-! ## State -/

/-- One machine’s registers and flags. -/
structure SMState where
  /-- Address of the next instruction. -/
  pc : BitVec 5 := 0
  /-- Scratch register X, often a loop counter. -/
  x : Word := 0
  /-- Scratch register Y. -/
  y : Word := 0
  /-- Input shift register: `in` collects bits here until they go to the RX FIFO. -/
  isr : Word := 0
  /-- Output shift register: a word from the TX FIFO, which `out` sends bit by bit. -/
  osr : Word := 0
  /-- How many bits are in the ISR since it was last emptied, 0..32. -/
  isrCnt : Nat := 0
  /-- How many bits have left the OSR since it was last filled, 0..32. It starts at 32, which means
  empty. -/
  osrCnt : Nat := 32
  /-- Delay cycles left after the last instruction. -/
  delay : Nat := 0
  /-- An instruction to run before the next one from memory. It comes from `out exec`, `mov exec` or
  the host. -/
  execPending : Option (BitVec 16) := none
  /-- The pending instruction is the host's: run it now and ignore its delay. -/
  hostExec : Bool := false
  /-- `irq wait` stalls until its flag clears. -/
  irqSetDone : Bool := false
  /-- The last instruction couldn't finish and will be tried again. -/
  stalled : Bool := false
  /-- Words from the host. -/
  tx : Fifo := {}
  /-- Words to the host. -/
  rx : Fifo := {}
  /-- The clock divider's count. The machine runs when it is zero. -/
  divCount : Nat := 0
  /-- The CRC register, a running checksum. Single bits that are shifted in or out go into it if
  SHIFTCTRL says so. -/
  crc : Word := 0
  /-- The host wrote to a full TX FIFO. This flag and the next three are what FDEBUG shows. -/
  txOver : Bool := false
  /-- The host read from an empty RX FIFO. -/
  rxUnder : Bool := false
  /-- The machine had a word for a full RX FIFO. -/
  rxStall : Bool := false
  /-- The machine wanted a word from an empty TX FIFO. -/
  txStall : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- What all state machines share: the pins and the interrupt flags. -/
structure Shared where
  /-- The value of each pin, one bit per GPIO. -/
  pinsOut : Word := 0
  /-- The direction of each pin, 1 for output. -/
  pinsDir : Word := 0
  /-- The interrupt flags, with which machines signal to each other and to the host. -/
  irq : BitVec 8 := 0
  deriving DecidableEq, Repr, Inhabited

/-- What a state machine sees besides the shared state. -/
structure SMEnv where
  /-- The levels of the pins as programs read them: the pad's level (two clocks late, see
  `Corollary.Chip`) for a pin that can be an input, the driven value for an output, and zero for a
  pin that doesn't exist. -/
  pinsIn : Word
  /-- The program memory, which all machines read. -/
  imem : BitVec 5 → BitVec 16

/-- A restart, as the host asks for it in CTRL: everything goes back to its reset value except the
program counter, the FIFOs, the clock divider and the FDEBUG flags. -/
def SMState.restart (s : SMState) : SMState :=
  { pc := s.pc, tx := s.tx, rx := s.rx, divCount := s.divCount,
    txOver := s.txOver, rxUnder := s.rxUnder, rxStall := s.rxStall, txStall := s.txStall }

/-! ## Bit helpers -/

/-- A mask with the low `n` bits set, `n ≤ 32`. -/
def lowMask (n : Nat) : Word := BitVec.allOnes 32 >>> (32 - n)

/-- Writes the low `count` bits of `value` into `pins` from bit `base` on. After pin 31 comes pin 0
again. Each instruction that writes pins, and side-set too, does it through this function. -/
def writePins (base : BitVec 5) (count : Nat) (value pins : Word) : Word :=
  let mask := (lowMask count).rotateLeft base.toNat
  let v := value.rotateLeft base.toNat
  (pins &&& ~~~mask) ||| (v &&& mask)

/-- The level of pin `i`. Pin 32 is pin 0 again. -/
def readPin (pins : Word) (i : Nat) : Bool := pins.getLsbD (i % 32)

/-- Shifts `n` bits of `v` into the ISR. To the right, the new bits come in at the top, and to the
left, at the bottom. -/
def shiftIn (right : Bool) (isr : Word) (n : Nat) (v : Word) : Word :=
  if right then (isr >>> n) ||| (v <<< (32 - n))
  else (isr <<< n) ||| (v &&& lowMask n)

/-- Shifts `n` bits out of the OSR: the bits themselves, at the low end of a word, and what stays in
the register. -/
def shiftOut (right : Bool) (osr : Word) (n : Nat) : Word × Word :=
  if right then (osr &&& lowMask n, osr >>> n)
  else (osr >>> (32 - n), osr <<< n)

/-- Feeds one bit `b` to the CRC register, the step that every CRC in hardware is made of. If the
register shifts right, bit 0 decides whether the polynomial is added, and the polynomial has its
bits reversed. If it shifts left, bit 31 decides, and the polynomial sits at the top: a 15-bit CRC
takes bits 31 to 17, and the bits below stay zero. -/
def crcStep (right : Bool) (poly crc : Word) (b : Bool) : Word :=
  if right then
    (crc >>> 1) ^^^ (if crc.getLsbD 0 != b then poly else 0)
  else
    (crc <<< 1) ^^^ (if crc.getLsbD 31 != b then poly else 0)

/-- The CRC register after an `in` or `out` of `n` bits with first bit `b`. Only an instruction that
moves exactly one bit feeds it, and only when `enabled`. -/
def crcFeed (cfg : SMConfig) (enabled : Bool) (n : Nat) (b : Bool) (crc : Word) : Word :=
  if enabled ∧ n = 1 then crcStep cfg.shift.crcRight cfg.crcPoly crc b else crc

/-- Sets bit `k` of the interrupt flags. -/
def setFlag (f : BitVec 8) (k : Nat) : BitVec 8 := f ||| ((1 : BitVec 8) <<< k)
/-- Clears bit `k` of the interrupt flags. -/
def clearFlag (f : BitVec 8) (k : Nat) : BitVec 8 := f &&& ~~~((1 : BitVec 8) <<< k)

/-- Which interrupt flag an `irq` or `wait irq` means. With bit 4 of the field set (`rel`), the
machine's own number is added to the low two bits, so that the same program can use another flag on
each machine. Bit 2 stays. -/
def irqIndex (smId : Nat) (idx : BitVec 5) : Nat :=
  let base := idx.toNat % 8
  if idx.getLsbD 4 then (base / 4) * 4 + (base + smId) % 4 else base

/-! ## Delay and side-set

Five bits of each instruction are left for two things: how many cycles to wait afterwards, and
values for a few pins that change in the same cycle (side-set). The configuration says how many of
the five bits go to which. -/

/-- The delay/side-set field of an instruction, taken apart. -/
structure DsSplit where
  /-- This instruction writes the side-set pins. -/
  sideEnable : Bool
  /-- The values for the side-set pins. -/
  sideData : BitVec 5
  /-- Cycles to wait after the instruction. -/
  delay : Nat
  deriving Repr

/-- Takes the field apart. The side-set bits are at the top, below the enable bit if side-set is
optional, and the delay gets the bits that are left. -/
def splitDs (cfg : SMConfig) (ds : BitVec 5) : DsSplit :=
  let sideBits := min cfg.pins.sidesetCount.toNat 5
  let total := if cfg.exec.sideEn then 4 else 5
  let delayBits := total - sideBits
  { sideEnable := if cfg.exec.sideEn then ds.getLsbD 4 else decide (sideBits > 0)
    sideData := BitVec.ofNat 5 ((ds.toNat >>> delayBits) % 2 ^ sideBits)
    delay := ds.toNat % 2 ^ delayBits }

/-- Writes the side-set pins, or their directions if the machine is set up that way. -/
def applySideSet (cfg : SMConfig) (split : DsSplit) (sh : Shared) : Shared :=
  let count := min cfg.pins.sidesetCount.toNat 5
  if split.sideEnable ∧ count > 0 then
    let v := split.sideData.setWidth 32
    if cfg.exec.sidePindir then
      { sh with pinsDir := writePins cfg.pins.sidesetBase count v sh.pinsDir }
    else
      { sh with pinsOut := writePins cfg.pins.sidesetBase count v sh.pinsOut }
  else sh

/-! ## Execution

One function for each instruction. An instruction can move on, jump, or stall: then nothing else
happens and it is tried again in the next cycle. -/

/-- What comes out of trying one instruction. -/
structure ExecResult where
  /-- The machine's registers afterwards. -/
  s : SMState
  /-- The pins and flags afterwards. -/
  sh : Shared
  /-- The instruction couldn't finish and has to be tried again in the next cycle. -/
  stalled : Bool := false
  /-- Where to go on, if the instruction says so. -/
  jumpTo : Option (BitVec 5) := none
  /-- The instruction to run next in the place of the one from memory, if there is one (`out exec`,
  `mov exec`). -/
  execNext : Option (BitVec 16) := none

/-- What `mov` reads from `status`: all ones if the chosen FIFO holds fewer than `statusN` words,
and otherwise zero. -/
def statusValue (cfg : SMConfig) (s : SMState) : Word :=
  let lvl := if cfg.exec.statusSel then s.rx.level else s.tx.level
  if lvl < cfg.exec.statusN.toNat then BitVec.allOnes 32 else 0

/-- The pins as `in pins` and `mov` read them: rotated so that the machine's first input pin is bit
0. -/
def inPins (cfg : SMConfig) (env : SMEnv) : Word := env.pinsIn.rotateRight cfg.pins.inBase.toNat

/-- Writes the pins of `out pins` and `mov pins`. -/
def writeOutPins (cfg : SMConfig) (v pins : Word) : Word :=
  writePins cfg.pins.outBase (min cfg.pins.outCount.toNat 32) v pins

/-- Writes the pins of `set pins`. -/
def writeSetPins (cfg : SMConfig) (v pins : Word) : Word :=
  writePins cfg.pins.setBase (min cfg.pins.setCount.toNat 5) v pins

/-- `jmp`: go to `addr` if the condition holds. `x--` and `y--` count down whether or not the jump
is taken. -/
def execJmp (cfg : SMConfig) (env : SMEnv) (sh : Shared) (s : SMState)
    (cond : JmpCond) (addr : BitVec 5) : ExecResult :=
  let jump (s : SMState) (taken : Bool) : ExecResult :=
    { s := s, sh := sh, jumpTo := if taken then some addr else none }
  match cond with
  | .always => jump s true
  | .notX => jump s (s.x = 0)
  | .decX => jump { s with x := s.x - 1 } (s.x != 0)
  | .notY => jump s (s.y = 0)
  | .decY => jump { s with y := s.y - 1 } (s.y != 0)
  | .xNeY => jump s (s.x != s.y)
  | .pin => jump s (readPin env.pinsIn cfg.exec.jmpPin.toNat)
  | .notOsre => jump s (decide (s.osrCnt < thresh cfg.shift.pullThresh))

/-- `wait`: stall until the pin or flag has the level `pol`. A `wait 1 irq` also clears the flag
that it waited for. -/
def execWait (cfg : SMConfig) (smId : Nat) (env : SMEnv) (sh : Shared) (s : SMState)
    (pol : Bool) (src : WaitSrc) (idx : BitVec 5) : ExecResult :=
  match src with
  | .gpio =>
      { s := s, sh := sh, stalled := readPin env.pinsIn idx.toNat != pol }
  | .pin =>
      { s := s, sh := sh,
        stalled := readPin env.pinsIn (cfg.pins.inBase.toNat + idx.toNat) != pol }
  | .irq =>
      let k := irqIndex smId idx
      let flag := sh.irq.getLsbD k
      if flag != pol then { s := s, sh := sh, stalled := true }
      else if pol then { s := s, sh := { sh with irq := clearFlag sh.irq k } }
      else { s := s, sh := sh }
  | .reserved3 => { s := s, sh := sh }

/-- The word that `in` takes its bits from. -/
def inSource (cfg : SMConfig) (env : SMEnv) (s : SMState) : InSrc → Word
  | .pins => inPins cfg env
  | .x => s.x
  | .y => s.y
  | .null => 0
  | .reserved4 => 0
  | .reserved5 => 0
  | .isr => s.isr
  | .osr => s.osr

/-- `in`: shift `count` bits into the ISR. With autopush, a full ISR goes to the RX FIFO in the same
cycle, and if there is no room the whole instruction waits. -/
def execIn (cfg : SMConfig) (env : SMEnv) (sh : Shared) (s : SMState)
    (src : InSrc) (count : BitVec 5) : ExecResult :=
  let n := bitCount count
  let v := inSource cfg env s src
  let isr' := shiftIn cfg.shift.inShiftRight s.isr n v
  let cnt' := min 32 (s.isrCnt + n)
  let crc' := crcFeed cfg cfg.shift.crcIn n (v.getLsbD 0) s.crc
  if cfg.shift.autopush ∧ cnt' ≥ thresh cfg.shift.pushThresh then
    if s.rx.isFull then { s := { s with rxStall := true }, sh := sh, stalled := true }
    else { s := { s with isr := 0, isrCnt := 0, rx := s.rx.push isr', crc := crc' }, sh := sh }
  else { s := { s with isr := isr', isrCnt := cnt', crc := crc' }, sh := sh }

/-- `out`: shift `count` bits out of the OSR and send them to `dst`. With autopull, an empty OSR
means that the instruction waits for the host. -/
def execOut (cfg : SMConfig) (sh : Shared) (s : SMState)
    (dst : OutDst) (count : BitVec 5) : ExecResult :=
  let n := bitCount count
  if cfg.shift.autopull ∧ s.osrCnt ≥ thresh cfg.shift.pullThresh then
    -- `autopullRefill` ran at the start of this cycle and found the TX FIFO empty.
    { s := { s with txStall := true }, sh := sh, stalled := true }
  else
    let (v, osr') := shiftOut cfg.shift.outShiftRight s.osr n
    let s := { s with osr := osr', osrCnt := min 32 (s.osrCnt + n),
                      crc := crcFeed cfg cfg.shift.crcOut n (v.getLsbD 0) s.crc }
    match dst with
    | .pins => { s := s, sh := { sh with pinsOut := writeOutPins cfg v sh.pinsOut } }
    | .x => { s := { s with x := v }, sh := sh }
    | .y => { s := { s with y := v }, sh := sh }
    | .null => { s := s, sh := sh }
    | .pindirs => { s := s, sh := { sh with pinsDir := writeOutPins cfg v sh.pinsDir } }
    | .pc => { s := s, sh := sh, jumpTo := some (v.extractLsb' 0 5) }
    | .isr => { s := { s with isr := v, isrCnt := n }, sh := sh }
    | .exec => { s := s, sh := sh, execNext := some (v.extractLsb' 0 16) }

/-- `push`: move the ISR to the RX FIFO. With `iffull` it does nothing until the ISR has reached its
threshold. If there is no room, it waits with `block`, and without `block` the bits are lost. -/
def execPush (cfg : SMConfig) (sh : Shared) (s : SMState) (ifFull block : Bool) : ExecResult :=
  if ifFull ∧ s.isrCnt < thresh cfg.shift.pushThresh then { s := s, sh := sh }
  else if s.rx.isFull then
    if block then { s := { s with rxStall := true }, sh := sh, stalled := true }
    else { s := { s with isr := 0, isrCnt := 0, rxStall := true }, sh := sh }
  else { s := { s with isr := 0, isrCnt := 0, rx := s.rx.push s.isr }, sh := sh }

/-- `pull`: fill the OSR from the TX FIFO. With `ifempty`, or with autopull on, it does nothing
while the OSR still has bits to send. If there is no word, it waits with `block`, and without
`block` it takes X instead. -/
def execPull (cfg : SMConfig) (sh : Shared) (s : SMState) (ifEmpty block : Bool) : ExecResult :=
  if (ifEmpty ∨ cfg.shift.autopull) ∧ s.osrCnt < thresh cfg.shift.pullThresh then
    { s := s, sh := sh }
  else if s.tx.isEmpty then
    if block then { s := { s with txStall := true }, sh := sh, stalled := true }
    else { s := { s with osr := s.x, osrCnt := 0 }, sh := sh }
  else { s := { s with osr := s.tx.peek, osrCnt := 0, tx := s.tx.drop }, sh := sh }

/-- The word that `mov` reads. -/
def movSource (cfg : SMConfig) (env : SMEnv) (s : SMState) : MovSrc → Word
  | .pins => inPins cfg env
  | .x => s.x
  | .y => s.y
  | .null => 0
  | .crc => s.crc
  | .status => statusValue cfg s
  | .isr => s.isr
  | .osr => s.osr

/-- What `mov` does to the word on the way. -/
def movApply (op : MovOp) (v : Word) : Word :=
  match op with
  | .none => v
  | .invert => ~~~v
  | .reverse => v.reverse
  | .reserved3 => v

/-- `mov`: read, maybe invert or reverse, write. A write to the ISR or OSR resets that register's
shift count. -/
def execMov (cfg : SMConfig) (env : SMEnv) (sh : Shared) (s : SMState)
    (dst : MovDst) (op : MovOp) (src : MovSrc) : ExecResult :=
  let v := movApply op (movSource cfg env s src)
  match dst with
  | .pins => { s := s, sh := { sh with pinsOut := writeOutPins cfg v sh.pinsOut } }
  | .x => { s := { s with x := v }, sh := sh }
  | .y => { s := { s with y := v }, sh := sh }
  | .crc => { s := { s with crc := v }, sh := sh }
  | .exec => { s := s, sh := sh, execNext := some (v.extractLsb' 0 16) }
  | .pc => { s := s, sh := sh, jumpTo := some (v.extractLsb' 0 5) }
  | .isr => { s := { s with isr := v, isrCnt := 0 }, sh := sh }
  | .osr => { s := { s with osr := v, osrCnt := 0 }, sh := sh }

/-- `irq`: raise or clear a flag. With `wait` it raises the flag once and then stalls until somebody
clears it. -/
def execIrq (smId : Nat) (sh : Shared) (s : SMState) (clear wait : Bool) (idx : BitVec 5) :
    ExecResult :=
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

/-- `set`: write five bits to pins, pin directions, X or Y. -/
def execSet (cfg : SMConfig) (sh : Shared) (s : SMState) (dst : SetDst) (data : BitVec 5) :
    ExecResult :=
  let v : Word := data.setWidth 32
  match dst with
  | .pins => { s := s, sh := { sh with pinsOut := writeSetPins cfg v sh.pinsOut } }
  | .x => { s := { s with x := v }, sh := sh }
  | .y => { s := { s with y := v }, sh := sh }
  | .pindirs => { s := s, sh := { sh with pinsDir := writeSetPins cfg v sh.pinsDir } }
  | _ => { s := s, sh := sh }

/-- Tries one instruction: picks the function for it. -/
def execOp (cfg : SMConfig) (smId : Nat) (env : SMEnv) (sh : Shared) (s : SMState) :
    Op → ExecResult
  | .jmp cond addr => execJmp cfg env sh s cond addr
  | .wait pol src idx => execWait cfg smId env sh s pol src idx
  | .in_ src count => execIn cfg env sh s src count
  | .out dst count => execOut cfg sh s dst count
  | .push ifFull block _ => execPush cfg sh s ifFull block
  | .pull ifEmpty block _ => execPull cfg sh s ifEmpty block
  | .mov dst op src => execMov cfg env sh s dst op src
  | .irq _ clear wait idx => execIrq smId sh s clear wait idx
  | .set dst data => execSet cfg sh s dst data

/-- With autopull, an empty OSR is refilled before the instruction runs, if the host has sent a
word. -/
def autopullRefill (cfg : SMConfig) (s : SMState) : SMState :=
  if cfg.shift.autopull ∧ s.osrCnt ≥ thresh cfg.shift.pullThresh ∧ ¬ s.tx.isEmpty then
    { s with osr := s.tx.peek, osrCnt := 0, tx := s.tx.drop }
  else s

/-- The instruction that is up: a pending one if there is one, and otherwise the one at the program
counter. -/
def SMState.currentWord (env : SMEnv) (s : SMState) : BitVec 16 :=
  match s.execPending with
  | some w => w
  | none => env.imem s.pc

/-- One execution cycle of machine `smId`. A machine that is still in a delay counts it down and
does nothing else. Otherwise it decodes its instruction, tries it, writes the side-set pins (also
when the instruction stalls) and works out what comes next. -/
def SM.tick (cfg : SMConfig) (smId : Nat) (env : SMEnv) (sh : Shared) (s : SMState) :
    SMState × Shared :=
  if s.delay > 0 ∧ ¬ s.hostExec then
    ({ s with delay := s.delay - 1 }, sh)
  else
    let word := s.currentWord env
    let i := decode word
    let split := splitDs cfg i.ds
    -- A `pull` takes its word from the FIFO itself, so there is no refill before it. That way a
    -- cycle never takes more than one word out of a FIFO.
    let isPull := match i.op with | .pull .. => true | _ => false
    let s := if isPull then s else autopullRefill cfg s
    let r := execOp cfg smId env sh s i.op
    let r := { r with sh := applySideSet cfg split r.sh }
    if r.stalled then
      ({ r.s with stalled := true }, r.sh)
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
          stalled := false }, r.sh)

end Corollary
