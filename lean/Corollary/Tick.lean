import Corollary.Scenarios.Fuzz

/-!
# One clock from a random state

The scenarios run whole programs, and a program only ever visits a tiny part of what a state machine
can be in. So this file also makes random machine states, settings, instructions and FIFO contents,
most of which no program would ever reach, and works out with the model what one clock should do to
each. `test/tick` then loads the same states into the Verilog of `corollary_sm`, clocks it once and
compares every register and output.

`Tick.clock` is that one clock for one machine, with the pins that it sees as a free input. It is
the body of `ChipState.step`, and the theorem `ChipState.step_eq` says so for every state.
`Tick.write` writes the vectors as text: three lines that describe the layout, then one line for
each vector with the packed input and the packed expected result.

A run that passes is evidence for the states that were drawn. The statement about all states is the
proof in `Rtl`. The generators at the top are shared with `corollary fuzz` (`Main.lean`), which
writes random scenarios.
-/

namespace Corollary

/-! ## Random generators -/

/-- A computation that draws random numbers. The generator is the `Rng` of
`Corollary.Scenarios.Fuzz`, so a seed always gives the same vectors. -/
abbrev Gen := StateM Rng

namespace Gen

/-- A value in `[0, n)`, close to uniform, for `0 < n ≤ 2^31`. -/
def below (n : Nat) : Gen Nat := modifyGet fun r => let p := r.below n; (p.2, p.1)

/-- `true` with probability `num / den`. -/
def chance (num den : Nat) : Gen Bool := do
  let v ← below den
  return decide (v < num)

/-- A uniform value of `w` bits, drawn 16 bits at a time. -/
def bits (w : Nat) : Gen (BitVec w) := do
  let mut v : Nat := 0
  for _ in [0:(w + 15) / 16] do
    let d ← below 65536
    v := v * 65536 + d
  return BitVec.ofNat w v

/-- A 32-bit value that is often at a corner that conditions test: zero, all ones, a small number or
a single bit. Otherwise it's uniform. -/
def word : Gen Word := do
  let kind ← below 8
  let small ← below 4
  let pos ← below 32
  let any ← bits 32
  let w : Word :=
    match kind with
    | 0 => 0
    | 1 => BitVec.allOnes 32
    | 2 => BitVec.ofNat 32 small
    | 3 => (1 : Word) <<< pos
    | _ => any
  return w

/-- An instruction word. One `in` or `out` in four gets a bit count of 1, since only those feed the
CRC register. With `free`, the word is otherwise any of the 65,536. Without it, three words in four
are kept from blocking (`wait` becomes `in pins`, and `push`, `pull` and `irq` lose their blocking
flag), so that a random program keeps running. -/
def instr (free : Bool) : Gen (BitVec 16) := do
  let w ← bits 16
  let one ← chance 1 4
  let any ← chance 1 4
  let opc := w.extractLsb' 13 3
  let w := if (opc = 2 ∨ opc = 3) ∧ one then (w &&& 0xFFE0) ||| 1 else w
  if free ∨ any then return w
  let i := decode w
  let op : Op :=
    match i.op with
    | .wait _ _ idx => .in_ .pins idx
    | .push f _ low => .push f false low
    | .pull e _ low => .pull e false low
    | .irq h c _ idx => .irq h c false idx
    | op => op
  return encode { i with op := op }

/-- Settings with every stored bit uniform, except that the divider is 0 or 1 one time in four. -/
def config : Gen SMConfig := do
  let div ← bits 16
  let small ← below 8
  let exec ← bits 32
  let shift ← bits 32
  let pins ← bits 32
  let poly ← bits 32
  return { clkdiv := if small < 2 then BitVec.ofNat 16 small else div
           exec := ExecCtrl.ofWord exec
           shift := ShiftCtrl.ofWord shift
           pins := PinCtrl.ofWord pins
           crcPoly := poly }

/-- A FIFO with 0 to `fifoDepth` words, each level equally likely. -/
def fifo : Gen Fifo := do
  let n ← below (fifoDepth + 1)
  let mut data : List Word := []
  for _ in [0:n] do
    let w ← word
    data := w :: data
  return { data := data }

/-- A shift count in 0..32, at one of the two ends half of the time. -/
def count : Gen Nat := do
  let kind ← below 4
  let any ← below 33
  let n : Nat :=
    match kind with
    | 0 => 0
    | 1 => 32
    | _ => any
  return n

/-- A machine state within what the Verilog's registers can hold: shift counts 0..32, a delay of
0..31, a divider count below 2^16, FIFO levels 0..4. The delay is zero seven times in eight and the
divider count three times in four, so most states execute something. The flags are drawn one by one,
so there are states in here that no program reaches, for example a host instruction flag without an
instruction. -/
def state : Gen SMState := do
  let pc ← bits 5
  let x ← word
  let y ← word
  let same ← chance 1 8
  let isr ← word
  let osr ← word
  let isrCnt ← count
  let osrCnt ← count
  let delay ← below 32
  let idle ← chance 7 8
  let pend ← instr true
  let has ← chance 1 3
  let hostExec ← chance 1 6
  let irqSetDone ← chance 1 4
  let stalled ← chance 1 2
  let tx ← fifo
  let rx ← fifo
  let div ← bits 16
  let due ← below 8
  let crc ← word
  let txOver ← chance 1 2
  let rxUnder ← chance 1 2
  let rxStall ← chance 1 2
  let txStall ← chance 1 2
  return { pc, x, y := if same then x else y, isr, osr, isrCnt, osrCnt
           delay := if idle then 0 else delay
           execPending := if has then some pend else none
           hostExec, irqSetDone, stalled, tx, rx
           divCount := if due < 6 then 0 else if due = 6 then 1 else div.toNat
           crc, txOver, rxUnder, rxStall, txStall }

end Gen

/-! ## One clock of one machine -/

namespace ChipState

/-- What `step` does with the host's operation before the machines run: a read gives its value and
has its side effect. -/
def hostPre (st : ChipState) : Option HostOp → Option Word × ChipState
  | some (.read a) => (some (st.hostRead a).1, (st.hostRead a).2)
  | _ => (none, st)

/-- What `step` does with the host's operation after the machines ran: a write takes effect. -/
def hostPost (st : ChipState) : Option HostOp → ChipState
  | some (.write a v) => st.hostWrite a v
  | _ => st

/-- One clock of the chip, taken apart: the host's read, then `stepSM` for each machine in the order
of their numbers with the pins as they are after the read, then the host's write, then the
synchronizer. This holds for every state, all pads and every host operation. -/
theorem step_eq (st : ChipState) (pads : BitVec 20) (op : Option HostOp) :
    st.step pads op =
      (let pre := st.hostPre op
       let run := (List.range numSM).foldl (fun st i => st.stepSM pre.2.pinsView i) pre.2
       let fin := run.hostPost op
       ({ fin with sync2 := fin.sync1, sync1 := pads }, pre.1)) := by
  cases op with
  | none => rfl
  | some o => cases o <;> rfl

end ChipState

namespace Tick

/-- One clock as machine `i` alone sees it, with the pins that it sees as an input: the body of
`ChipState.step` for one machine (see `ChipState.step_eq`). One clock of a `corollary_sm` in the
Verilog has to do the same. -/
def clock (st : ChipState) (view : Word) (i : Nat) (op : Option HostOp) : ChipState :=
  ((st.hostPre op).2.stepSM view i).hostPost op

/-- One test vector: everything that decides what a machine does in one clock. -/
structure Vec where
  /-- Which machine this is, `SM_ID` in the Verilog. -/
  sm : Nat
  /-- The machine's enable bit in CTRL. -/
  en : Bool
  /-- The machine's settings. -/
  cfg : SMConfig
  /-- The word that the program memory has, at every address. -/
  word : BitVec 16
  /-- The levels that the machine sees at the pins. All 32 bits are free. -/
  view : Word
  /-- The pins and interrupt flags before the clock. -/
  sh : Shared
  /-- The machine's registers before the clock. -/
  s : SMState
  /-- What the host does, if anything, to a register of this machine. -/
  op : Option HostOp
  /-- What is on the host's address bus while the operation doesn't use it. -/
  busAddr : BitVec 7
  /-- What is on the host's data bus while the operation doesn't use it. -/
  busData : Word
  /-- Where the TX FIFO's read pointer starts. The model has no such pointer, so the result must not
  depend on it. -/
  txRot : BitVec 2
  /-- Where the RX FIFO's read pointer starts. The result must not depend on this one either. -/
  rxRot : BitVec 2
  /-- What to put into registers that the model says nothing about: the FIFO entries above the level
  (`2 * fifoDepth` words). -/
  pad : List Word
  /-- What to put into the register of the pending instruction when there is none. The model says
  nothing about it then. -/
  execPad : BitVec 16

/-- A host operation that reaches a port of machine `i`, or none. Out of 16: a TX push 3, an RX pop
3, a write to CTRL (which can restart the machine or its divider) 1, a clear of FDEBUG 2, a write of
the program counter 1, an executed instruction 1, a write of the CRC register 1, and none 4. -/
def hostOp (i : Nat) : Gen (Option HostOp) := do
  let v ← Gen.bits 32
  let w ← Gen.instr true
  let kind ← Gen.below 16
  let op : Option HostOp :=
    match kind with
    | 0 | 1 | 2 => some (.write (Reg.txf i) v)
    | 3 | 4 | 5 => some (.read (Reg.rxf i))
    | 6 => some (.write Reg.ctrl v)
    | 7 | 8 => some (.write Reg.fdebug v)
    | 9 => some (.write (Reg.smAddr i) v)
    | 10 => some (.write (Reg.smInstr i) (w.setWidth 32))
    | 11 => some (.write (Reg.smCrc i) v)
    | _ => none
  return op

/-- Moves one comparison to its edge. One time in eight each, the `status` level, the push threshold
or the pull threshold becomes the number that it is compared with, or one more or one less. Uniform
draws hit these edges too rarely to tell a `<` from a `≤`. -/
def couple (cfg : SMConfig) (s : SMState) : Gen SMConfig := do
  let kind ← Gen.below 8
  let d ← Gen.below 3
  let near (n : Nat) : Nat := n + d - 1
  let cfg : SMConfig :=
    match kind with
    | 0 =>
        let lvl := if cfg.exec.statusSel then s.rx.level else s.tx.level
        { cfg with exec := { cfg.exec with statusN := BitVec.ofNat 3 (near lvl) } }
    | 1 => { cfg with shift := { cfg.shift with pushThresh := BitVec.ofNat 5 (near s.isrCnt) } }
    | 2 => { cfg with shift := { cfg.shift with pullThresh := BitVec.ofNat 5 (near s.osrCnt) } }
    | _ => cfg
  return cfg

/-- A random vector. -/
def gen : Gen Vec := do
  let sm ← Gen.below numSM
  let en ← Gen.chance 7 8
  let cfg ← Gen.config
  let word ← Gen.instr true
  let view ← Gen.bits 32
  let pinsOut ← Gen.bits 32
  let pinsDir ← Gen.bits 32
  let irq ← Gen.bits 8
  let s ← Gen.state
  let cfg ← couple cfg s
  let op ← hostOp sm
  let busAddr ← Gen.bits 7
  let busData ← Gen.bits 32
  let txRot ← Gen.bits 2
  let rxRot ← Gen.bits 2
  let mut pad : List Word := []
  for _ in [0:2 * fifoDepth] do
    let w ← Gen.bits 32
    pad := w :: pad
  let execPad ← Gen.bits 16
  return { sm, en, cfg, word, view, sh := { pinsOut, pinsDir, irq }, s, op, busAddr, busData,
           txRot, rxRot, pad, execPad }

/-- The chip that a vector describes: machine `v.sm` with its state and settings, the same word
everywhere in the program memory, the shared registers, and the rest as after a reset. -/
def Vec.chip (v : Vec) : ChipState :=
  (({ imem := Array.replicate imemSize v.word
      enabled := if v.en then (1 : BitVec 4) <<< v.sm else 0
      shared := v.sh } : ChipState).setSM v.sm v.s).setCfg v.sm v.cfg

/-! ## Packing

A vector travels to the Verilog as one long number, field after field. -/

/-- A named field of a packed vector. -/
structure Field where
  /-- The name of the register or port. -/
  name : String
  /-- The width of the field in bits. -/
  width : Nat
  /-- The value of the field. -/
  val : Nat

/-- A field with the value of a bit vector. -/
def bv (name : String) {w : Nat} (v : BitVec w) : Field := ⟨name, w, v.toNat⟩
/-- A field of one bit. -/
def flag (name : String) (b : Bool) : Field := ⟨name, 1, b.toNat⟩
/-- A field of `width` bits with a number of the model. -/
def num (name : String) (width val : Nat) : Field := ⟨name, width, val⟩

/-- All fields as one number, the first one in the top bits, like a concatenation in Verilog. A
value that is too wide for its field spills into the one above. That is on purpose: a number that
the Verilog's register couldn't hold then shows up as a mismatch and isn't cut off silently. -/
def pack (fs : List Field) : Nat := fs.foldl (fun acc f => acc * 2 ^ f.width + f.val) 0

/-- The names and widths of the fields as `name:width`, in the order of packing. -/
def layout (fs : List Field) : String :=
  " ".intercalate (fs.map fun f => s!"{f.name}:{f.width}")

/-- A number in hexadecimal, without a prefix. -/
def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

/-- The registers of `corollary_sm` and its two FIFOs for a state of the model, FIFO words oldest
first. `pad` and `execPad` fill what the model leaves open. -/
def regs (s : SMState) (pad : List Word) (execPad : BitVec 16) : List Field :=
  let queue (name : String) (f : Fifo) (pad : List Word) : List Field :=
    num s!"{name}_count" 3 f.level ::
      ((f.data ++ pad).take fifoDepth).zipIdx.map fun (w, k) => bv s!"{name}_q{k}" w
  [ bv "pc" s.pc, bv "x" s.x, bv "y" s.y, bv "isr" s.isr, bv "osr" s.osr, bv "crc" s.crc,
    num "isr_cnt" 6 s.isrCnt, num "osr_cnt" 6 s.osrCnt, num "delay" 5 s.delay,
    bv "exec_pending" (s.execPending.getD execPad), flag "exec_valid" s.execPending.isSome,
    flag "host_exec" s.hostExec, flag "irq_set_done" s.irqSetDone, flag "stalled" s.stalled,
    num "div_count" 16 s.divCount,
    flag "f_txstall" s.txStall, flag "f_txover" s.txOver, flag "f_rxunder" s.rxUnder,
    flag "f_rxstall" s.rxStall ] ++
    queue "tx" s.tx (pad.take fifoDepth) ++ queue "rx" s.rx (pad.drop fifoDepth)

/-- What `corollary_sm` puts on its status outputs for machine `i`. -/
def status (st : ChipState) (i : Nat) : List Field :=
  let s := st.sm i
  [ bv "imem_addr" s.pc, bv "rxf_rdata" (st.hostRead (Reg.rxf i)).1,
    flag "tx_full" s.tx.isFull, flag "tx_empty" s.tx.isEmpty,
    flag "rx_full" s.rx.isFull, flag "rx_empty" s.rx.isEmpty,
    num "tx_level" 3 s.tx.level, num "rx_level" 3 s.rx.level,
    num "fdebug" 4 (pack [flag "" s.txStall, flag "" s.txOver, flag "" s.rxUnder,
      flag "" s.rxStall]),
    flag "stalled_o" s.stalled, bv "pc_o" s.pc,
    num "isr_cnt_o" 6 s.isrCnt, num "osr_cnt_o" 6 s.osrCnt,
    bv "instr_o" (s.currentWord { pinsIn := 0, imem := st.imemFn }), bv "crc_o" s.crc ]

/-- What the Verilog gets for vector number `k`: its inputs for the clock (the host's operation as
strobes, address and data), then the registers to load. -/
def Vec.stimulus (v : Vec) (k : Nat) : List Field :=
  let (wr, rd, addr, data) : Bool × Bool × BitVec 7 × Word :=
    match v.op with
    | some (.write a d) => (true, false, a, d)
    | some (.read a) => (false, true, a, v.busData)
    | none => (false, false, v.busAddr, v.busData)
  [ num "id" 32 k, num "sm" 2 v.sm, flag "en" v.en,
    bv "cfg_clkdiv" v.cfg.clkdiv, num "cfg_execctrl" 21 v.cfg.exec.toWord.toNat,
    num "cfg_shiftctrl" 17 v.cfg.shift.toWord.toNat, bv "cfg_pinctrl" v.cfg.pins.toWord,
    bv "cfg_crcpoly" v.cfg.crcPoly, bv "imem_data" v.word, bv "pins_in" v.view,
    bv "pins_out_i" v.sh.pinsOut, bv "pins_dir_i" v.sh.pinsDir, bv "irq_i" v.sh.irq,
    flag "h_wr" wr, flag "h_rd" rd, bv "h_addr" addr, bv "h_wdata" data ] ++
    regs v.s v.pad v.execPad ++ [bv "tx_rd" v.txRot, bv "rx_rd" v.rxRot]

/-- What `clock` says must come out: the outputs before the clock edge, and the registers and
outputs after it. Registers that the model leaves open are zero here. -/
def Vec.expected (v : Vec) : List Field × List Field :=
  let st := v.chip
  let st' := clock st v.view v.sm v.op
  ([ bv "pins_out_o" st'.shared.pinsOut, bv "pins_dir_o" st'.shared.pinsDir,
     bv "irq_o" st'.shared.irq ] ++ status st v.sm,
   regs (st'.sm v.sm) (List.replicate (2 * fifoDepth) 0) 0 ++ status st' v.sm)

/-- The random number generator for a seed. -/
def draw (seed : Nat) : Rng := { s := UInt64.ofNat (seed * 7919 + 17) }

/-- The first three lines of the file: the layout of the input (`in`), of the outputs before the
edge (`pre`) and of everything after it (`post`). -/
def header : String :=
  let v := (Id.run (StateT.run gen (draw 0))).1
  let (pre, post) := v.expected
  s!"in {layout (v.stimulus 0)}\npre {layout pre}\npost {layout post}"

/-- One vector as a line of text in hexadecimal: the input, then the expected `pre` and `post`. -/
def Vec.line (v : Vec) (k : Nat) : String :=
  let (pre, post) := v.expected
  s!"{hex (pack (v.stimulus k))} {hex (pack pre)} {hex (pack post)}"

/-- Writes the header and `count` vectors for a seed to a file. -/
def write (seed count : Nat) (path : System.FilePath) : IO Unit := do
  let h ← IO.FS.Handle.mk path .write
  h.putStrLn header
  let mut rng := draw seed
  for k in [0:count] do
    let (v, r) := Id.run (StateT.run gen rng)
    rng := r
    h.putStrLn (v.line k)

end Tick

end Corollary
