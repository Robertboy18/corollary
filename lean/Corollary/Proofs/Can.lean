import Corollary.Lanes.Trace

/-!
# Sending and reading back a CAN frame

CAN is the bus that connects the computers in a car. A line that nobody pulls low is high, which CAN
calls *recessive*, and low is *dominant*. After five equal bits the sender puts in one bit of the
other kind, a *stuff bit*, so that the receivers don't lose the rhythm. Whoever got the frame says
so by pulling the line low for one bit near the end, the acknowledge.

Here `can_tx` runs on machine 0 at divider 5, which is 1 Mbit/s with a 25 MHz clock, and the host
pushes the words of one frame as the FIFO has room: identifier 0x123 and one data byte. The theorems
hold for each of the 256 bytes:

* `can_tx_frame`: CAN_TX is recessive for 16 clocks, then carries the encoder's stuffed frame bit
  for bit at 25 clocks per bit, then stays recessive.
* `can_rx_decodes`: if you sample CAN_TX once per bit, the receiver model takes the stuff bits out,
  checks the CRC and the bits with a fixed value, and gets the identifier and the byte back.
* `can_ack_seen`: with a node on the bus that acknowledges, the RX FIFO holds one word, 0, and the
  node has counted one frame.
* `can_no_ack`: with nobody else on the bus the RX FIFO holds one word, 1.

`can_codec_ids` is only about the encoder and the receiver model, for every 11-bit identifier.
`crc15_check_vector` in `Corollary.Programs.Can` ties the CRC to its published check value.

How the proofs go:

* `canReceive_canFrame`: destuffing undoes stuffing, so the receiver model gets every identifier and
  every payload of at most eight bytes back from its frame. `can_codec_ids` and `can_rx_decodes` are
  instances.
* `nodeRun_frame`: the node leaves a frame on CAN_RX with the acknowledge bit dominant and counts
  it, by induction on the bits of the frame.
* `run_node`: a node can take the place of a fixed stimulus with these levels, so the run against
  the node is a run in which we know the levels from outside.
* `canRuns`: the run on a quiet bus and the run with the acknowledge bit dominant, for all 256 bytes
  at once, in one evaluation by Lean's kernel (`Corollary.Lanes.runOver`). `quiet_of_runs` and
  `node_of_runs` say what that means for any chip and host that have the words of the frame.
-/

namespace Corollary.Proofs

open Programs

-- the kernel evaluates the runs, and the elaborator must not try to
attribute [local irreducible] runFeed ChipState.step ChipState.hostWrite
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- one evaluation at a time, so that their memory does not add up
set_option Elab.async false

/-! ## The frame encoder and the receiver model

`stuffFrom` is `stuffBits` without the accumulator, from any state of the run of equal bits. -/

/-- The run length after bit `b`, when `last` ended a run of `run` equal bits. 0 is the start. -/
def runAfter (run : Nat) (last b : Bool) : Nat := if run = 0 then 1 else if b = last then run + 1 else 1

/-- The stuffed bits for `bits` after a run of `run` bits equal to `last`. -/
def stuffFrom : List Bool → Nat → Bool → List Bool
  | [], run, last => if run = 5 then [!last] else []
  | b :: rest, run, last =>
      if run = 5 then (!last) :: b :: stuffFrom rest (runAfter 1 (!last) b) b
      else b :: stuffFrom rest (runAfter run last b) b

/-- The loop of `stuffBits` gives what it has collected so far, and then `stuffFrom`. -/
theorem stuffBits_go (bits : List Bool) : ∀ (run : Nat) (last : Bool) (acc : List Bool),
    stuffBits.go bits run last acc = acc.reverse ++ stuffFrom bits run last := by
  induction bits with
  | nil => intro run last acc; simp only [stuffBits.go, stuffFrom]; split <;> simp
  | cons b rest ih =>
      intro run last acc
      simp only [stuffBits.go, stuffFrom]
      split
      · simp [ih, runAfter]
      · simp [ih, runAfter]

/-- `stuffBits` is `stuffFrom` from the start of a stream. -/
theorem stuffBits_eq (bits : List Bool) : stuffBits bits = stuffFrom bits 0 false := by
  simp [stuffBits, stuffBits_go]

/-- After five equal bits comes a stuff bit, and it starts the next run. -/
theorem stuffFrom_five (bits : List Bool) (last : Bool) :
    stuffFrom bits 5 last = (!last) :: stuffFrom bits 1 (!last) := by
  cases bits <;> simp [stuffFrom]

/-- How long the run of equal bits at the end of `bits` is, and its level. A stuff bit that is due
there is already counted. -/
def runState : List Bool → Nat → Bool → Nat × Bool
  | [], run, last => (run, last)
  | b :: rest, run, last =>
      if runAfter run last b = 5 then runState rest 1 (!b) else runState rest (runAfter run last b) b

/-- No stuff bit is due after `runState`. -/
theorem runState_ne : ∀ (bits : List Bool) (run : Nat) (last : Bool), run ≠ 5 → (runState bits run last).1 ≠ 5
  | [], _, _, h => h
  | b :: rest, run, last, h => by
      rw [runState]
      split
      · exact runState_ne rest 1 _ (by decide)
      · rename_i h1; exact runState_ne rest _ _ h1

/-- After five equal bits the receiver drops the next one, the stuff bit, and a new run starts with
it. -/
theorem destuffN_five (s : Bool) (rest : List Bool) (n : Nat) (last : Bool) (acc : List Bool) :
    destuffN (s :: rest) n 5 last acc = destuffN rest n 1 s acc := by
  cases n <;> cases rest <;> simp [destuffN]

/-- **Destuffing undoes stuffing.** Reading `n` bits from the stuffed form of `bits`, with anything
behind it, gives the first `n` bits, and what is left is the stuffed form of the others. -/
theorem destuffN_stuffFrom : ∀ (n : Nat) (bits : List Bool) (run : Nat) (last : Bool) (acc more : List Bool),
    run ≠ 5 → n ≤ bits.length →
      destuffN (stuffFrom bits run last ++ more) n run last acc =
        some (acc.reverse ++ bits.take n,
          stuffFrom (bits.drop n) (runState (bits.take n) run last).1 (runState (bits.take n) run last).2 ++ more,
          runState (bits.take n) run last)
  | 0, bits, run, last, acc, more, h, _ => by
      generalize hx : stuffFrom bits run last ++ more = x
      cases x <;> simp [destuffN, h, runState, hx]
  | n + 1, [], _, _, _, _, _, hn => by simp at hn
  | n + 1, b :: bits, run, last, acc, more, h, hn => by
      have hn : n ≤ bits.length := by simpa using hn
      have e : (if run = 0 then 1 else if b = last then run + 1 else 1) = runAfter run last b := rfl
      simp only [stuffFrom, h, ite_false, List.cons_append, destuffN, e, List.take_succ_cons, List.drop_succ_cons, runState]
      by_cases h5 : runAfter run last b = 5
      · simp only [h5, ite_true]
        rw [stuffFrom_five, List.cons_append, destuffN_five,
          destuffN_stuffFrom n bits 1 (!b) (b :: acc) more (by decide) hn]
        simp
      · simp only [h5, ite_false]
        rw [destuffN_stuffFrom n bits _ b (b :: acc) more h5 hn]
        simp

/-! ### Bits and numbers -/

/-- One more bit at the end doubles the number and adds the bit. -/
theorem bitsToNat_append_one (l : List Bool) (b : Bool) : bitsToNat (l ++ [b]) = 2 * bitsToNat l + b.toNat := by
  simp [bitsToNat, List.foldl_append]; cases b <;> rfl

/-- The low `n` bits of `x`, the most significant first, read as a number are `x` modulo `2 ^ n`. -/
theorem bitsToNat_testBit (n : Nat) : ∀ x : Nat, bitsToNat ((List.range n).map fun i => x.testBit (n - 1 - i)) = x % 2 ^ n := by
  induction n with
  | zero => intro x; simp [bitsToNat, Nat.mod_one]
  | succ n ih =>
      intro x
      have h : (List.range (n + 1)).map (fun i => x.testBit (n + 1 - 1 - i)) =
          (List.range n).map (fun i => (x / 2).testBit (n - 1 - i)) ++ [x.testBit 0] := by
        rw [List.range_succ, List.map_append]
        congr 1
        · refine List.map_congr_left fun i hi => ?_
          have : i < n := List.mem_range.mp hi
          rw [← Nat.testBit_succ]; congr 1; omega
        · simp
      rw [h, bitsToNat_append_one, ih, Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, Nat.mod_mul, Nat.testBit_zero]
      have : (decide (x % 2 = 1)).toNat = x % 2 := by rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
      omega

/-- Reading the bits of a bit vector as a number gives its number back. -/
theorem bitsToNat_msbBits {w : Nat} (v : BitVec w) : bitsToNat (msbBits v) = v.toNat := by
  have := bitsToNat_testBit w v.toNat
  rw [Nat.mod_eq_of_lt v.isLt] at this
  exact this

/-- `msbBits` gives as many bits as the vector is wide. -/
@[simp] theorem length_msbBits {w : Nat} (v : BitVec w) : (msbBits v).length = w := by simp [msbBits]

/-- A list of bytes has eight bits for each byte. -/
theorem length_flatMap_msbBits (data : List (BitVec 8)) : (data.flatMap msbBits).length = 8 * data.length := by
  induction data with
  | nil => rfl
  | cons d data ih => simp [List.flatMap_cons, ih]; omega

/-- Cutting the bits of a list of bytes into bytes gives the list back. -/
theorem bytesOf_flatMap : ∀ data : List (BitVec 8), bytesOf (data.flatMap msbBits) = data
  | [] => rfl
  | d :: data => by
      have ih := bytesOf_flatMap data
      rw [bytesOf, length_flatMap_msbBits] at ih ⊢
      rw [show 8 * (d :: data).length / 8 = data.length + 1 by simp, List.range_succ_eq_map, List.map_cons, List.map_map]
      rw [show 8 * data.length / 8 = data.length by omega] at ih
      congr 1
      rw [List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.take_left' (length_msbBits d), bitsToNat_msbBits]
      simp

/-- **The receiver model inverts the encoder.** For every identifier and every payload of at most eight
bytes the frame, with any bits behind it, is received as that identifier and payload. -/
theorem canReceive_canFrame (id : BitVec 11) (data : List (BitVec 8)) (hd : data.length ≤ 8) (more : List Bool) :
    canReceive (canFrame id data ++ more) = some (id, data) := by
  have hl := length_flatMap_msbBits data
  obtain ⟨crc, hc⟩ : ∃ crc, crc = crc15 (canBody id data) := ⟨_, rfl⟩
  obtain ⟨head, hh⟩ : ∃ head, head = [false] ++ msbBits id ++ [false, false, false] ++ msbBits (BitVec.ofNat 4 data.length) :=
    ⟨_, rfl⟩
  have hb : canBody id data = head ++ data.flatMap msbBits := by rw [hh]; rfl
  have h19 : head.length = 19 := by simp [hh]
  have hs : canStuffed id data = stuffFrom (head ++ (data.flatMap msbBits ++ msbBits crc)) 0 false := by
    show stuffBits (canBody id data ++ msbBits (crc15 (canBody id data))) = _
    rw [← hc, stuffBits_eq, hb, List.append_assoc]
  have hid : (head.drop 1).take 11 = msbBits id := by
    rw [hh, List.append_assoc, List.append_assoc]
    exact List.take_left' (length_msbBits id)
  have hlen : (head.drop 15).take 4 = msbBits (BitVec.ofNat 4 data.length) := by
    rw [hh, List.drop_left' (by simp), List.take_of_length_le (by simp)]
  have hbits : head.getD 0 true = false ∧ head.getD 12 true = false ∧ head.getD 13 true = false := by
    subst hh
    refine ⟨rfl, ?_, ?_⟩ <;> simp [List.getD_eq_getElem?_getD]
  have e : canFrame id data ++ more = stuffFrom (head ++ (data.flatMap msbBits ++ msbBits crc)) 0 false ++
      ([true, true, true] ++ List.replicate 7 true ++ List.replicate 3 true ++ more) := by
    simp only [canFrame, hs, List.append_assoc]
  rw [canReceive, e, destuffN_stuffFrom 19 _ 0 false [] _ (by decide) (by simp [h19])]
  have t19 : (head ++ (data.flatMap msbBits ++ msbBits crc)).take 19 = head := List.take_left' h19
  have d19 : (head ++ (data.flatMap msbBits ++ msbBits crc)).drop 19 = data.flatMap msbBits ++ msbBits crc :=
    List.drop_left' h19
  have hS := runState_ne head 0 false (by decide)
  rw [t19, d19]
  generalize runState head 0 false = S at hS ⊢
  have hn : min (BitVec.ofNat 4 data.length).toNat 8 = data.length := by rw [BitVec.toNat_ofNat]; omega
  have t2 : (data.flatMap msbBits ++ msbBits crc).take (8 * data.length + 15) = data.flatMap msbBits ++ msbBits crc :=
    List.take_of_length_le (by simp [hl])
  have d2 : (data.flatMap msbBits ++ msbBits crc).drop (8 * data.length + 15) = [] :=
    List.drop_of_length_le (by simp [hl])
  have h2 := destuffN_stuffFrom (8 * data.length + 15) (data.flatMap msbBits ++ msbBits crc) S.1 S.2 []
    ([true, true, true] ++ List.replicate 7 true ++ List.replicate 3 true ++ more) hS (by simp [hl])
  have hS2 := runState_ne (data.flatMap msbBits ++ msbBits crc) S.1 S.2 hS
  rw [t2, d2] at h2
  generalize runState (data.flatMap msbBits ++ msbBits crc) S.1 S.2 = S2 at h2 hS2
  have htk : (data.flatMap msbBits ++ msbBits crc).take (8 * data.length) = data.flatMap msbBits := List.take_left' hl
  have hdr : (data.flatMap msbBits ++ msbBits crc).drop (8 * data.length) = msbBits crc := List.drop_left' hl
  have hcrc : crc15 (head ++ data.flatMap msbBits) = BitVec.ofNat 15 crc.toNat := by rw [← hb, ← hc]; simp
  simp only [List.reverse_nil, List.nil_append, Option.bind_eq_bind, Option.bind_some, Option.pure_def, hid, hlen, hbits,
    and_self, guard, ite_true, bitsToNat_msbBits, hn, h2, htk, hdr, hcrc, stuffFrom, hS2, ite_false, bytesOf_flatMap]
  simp

/-- Stuffing adds at most one bit for every four, where the run before `bits` counts too. -/
theorem length_stuffFrom : ∀ (bits : List Bool) (run : Nat) (last : Bool), run ≤ 5 →
    (stuffFrom bits run last).length ≤ bits.length + (bits.length + run - 1) / 4
  | [], run, last, h => by
      rw [stuffFrom]; split
      · simp [*]
      · simp
  | b :: bits, run, last, h => by
      have h1 : ∀ r l, 1 ≤ r → r < 5 → runAfter r l b ≤ r + 1 ∧ 1 ≤ runAfter r l b := by
        intro r l h1 h2; rw [runAfter]; split <;> (try split) <;> omega
      rw [stuffFrom]
      split
      · have := h1 1 (!last) (by decide) (by decide)
        have ih := length_stuffFrom bits (runAfter 1 (!last) b) b (by omega)
        simp only [List.length_cons]; omega
      · by_cases h0 : run = 0
        · subst h0
          have ih := length_stuffFrom bits 1 b (by decide)
          simp only [runAfter, ite_true, List.length_cons]; omega
        · have := h1 run last (by omega) (by omega)
          have ih := length_stuffFrom bits (runAfter run last b) b (by omega)
          simp only [List.length_cons]; omega

/-- A frame has at most 47 bits, the bits of its payload, and one stuff bit for every four of those
that are stuffed. -/
theorem length_canFrame (id : BitVec 11) (data : List (BitVec 8)) :
    (canFrame id data).length ≤ 47 + 8 * data.length + (33 + 8 * data.length) / 4 := by
  have h := length_stuffFrom (canBody id data ++ msbBits (crc15 (canBody id data))) 0 false (by decide)
  have hb : (canBody id data ++ msbBits (crc15 (canBody id data))).length = 34 + 8 * data.length := by
    simp only [canBody, List.length_append, length_flatMap_msbBits, length_msbBits, List.length_cons, List.length_nil]
    omega
  rw [hb] at h
  have hs : canStuffed id data = stuffFrom (canBody id data ++ msbBits (crc15 (canBody id data))) 0 false :=
    stuffBits_eq _
  simp only [canFrame, hs, List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  omega

/-! ## The runs of the theorems -/

/-- The identifier that the theorems use. -/
def canId : BitVec 11 := 0x123

/-- Cycles before the frame's first bit reaches the pad. The machine asks for the header at cycle 0
and doesn't get it yet, reads it at cycle 5 and the second count at cycle 10, and shifts the first
bit out at cycle 15. -/
def canLead : Nat := 16

/-- For how many cycles the theorems run the chip: enough for the longest frame with one byte (66
bits) and the padding to a whole number of words. -/
def canCycles : Nat := 1700

/-- The chip with the transmitter loaded on machine 0 and switched on. -/
def canStart : ChipState := enable (loaded canTxSm (canTx canDiv)) (1 <<< canTxSm)

/-- One frame with the data byte `b`, against `env`. -/
def canRun (env : Env) (b : BitVec 8) : List ChipOut × ChipState × Env :=
  runFeed canStart canTxSm (canWords canId [b]) env canCycles

/-- A bus that nobody else drives. -/
def canQuietEnv : Env := constEnv (BitVec.allOnes 20)

/-- CAN_TX in every cycle of the run on a quiet bus. -/
def canTrace (b : BitVec 8) : List Bool := pinTrace (canRun canQuietEnv b).1 canTxPin

/-- What CAN_TX should look like: idle, the encoder's frame at `canBitCycles` cycles per bit, idle. -/
def canExpected (b : BitVec 8) : List Bool :=
  let frame := canFrame canId [b]
  List.replicate canLead true ++ frame.flatMap (List.replicate canBitCycles) ++
    List.replicate (canCycles - canLead - canBitCycles * frame.length) true

/-- One sample per bit from the first bit of the frame on, at the point in the bit where the node
model takes it too. -/
def canSamples (trace : List Bool) : List Bool :=
  (List.range ((trace.length - canLead) / canBitCycles)).map fun k =>
    trace.getD (canLead + k * canBitCycles + canSamplePoint) true

/-- The node model on the bus. The bus has already been idle for the seven bit times that a node
waits for before a frame may start. -/
def canNodeEnv : Env :=
  .canNode { tx := canTxPin, rx := canRxPin, bitCycles := canBitCycles, samplePoint := canSamplePoint,
             idle := 7 * canBitCycles }

/-- The CAN node, if there is one in this environment. -/
def nodeOf : Env → Option CanNode
  | .canNode m => some m
  | _ => none

/-- What the run against the node leaves: the RX FIFO, and how many frames the node has counted. -/
def canAckRun (b : BitVec 8) : List Word × Nat :=
  let (_, st, env) := canRun canNodeEnv b
  ((st.sm canTxSm).rx.data, ((nodeOf env).map (·.acks)).getD 0)

/-! ## Lines -/

/-- A line that is high for `lead` cycles, carries `bits` at `canBitCycles` cycles each and is high
again, `cycles` cycles in all, in runs of equal cycles. -/
def lineOf (lead cycles : Nat) (bits : List Bool) : List (Nat × Bool) :=
  (lead, true) :: bits.map (fun x => (canBitCycles, x)) ++ [(cycles - lead - canBitCycles * bits.length, true)]

/-- Runs of `n` cycles for each bit are, cycle by cycle, the bits with each of them `n` times. -/
theorem expand_bits (n : Nat) (bits : List Bool) :
    Lanes.expand (bits.map fun x => (n, x)) = bits.flatMap (List.replicate n) := by
  simp [Lanes.expand, List.flatMap_map]

/-- Cycle by cycle, the line of `lineOf` is high for `lead` cycles, then has every bit for one bit
time, and is high again until the end. -/
theorem expand_lineOf (lead cycles : Nat) (bits : List Bool) : Lanes.expand (lineOf lead cycles bits) = List.replicate lead true ++
    bits.flatMap (List.replicate canBitCycles) ++ List.replicate (cycles - lead - canBitCycles * bits.length) true := by
  rw [lineOf, Lanes.expand_append, Lanes.expand_cons, expand_bits]
  simp

/-- `m` high bits of `n` cycles each are `n * m` high cycles. -/
theorem flatMap_replicate_true (n : Nat) : ∀ m : Nat, (List.replicate m true).flatMap (List.replicate n) = List.replicate (n * m) true
  | 0 => rfl
  | m + 1 => by
      rw [List.replicate_succ, List.flatMap_cons, flatMap_replicate_true n m, List.replicate_append_replicate]
      congr 1; rw [Nat.mul_succ]; omega

/-- High bits at the end make no difference, because the line is high after the last bit anyway. -/
theorem expand_lineOf_pad {lead cycles : Nat} (bits : List Bool) (m : Nat) (h : lead + canBitCycles * (bits.length + m) ≤ cycles) :
    Lanes.expand (lineOf lead cycles (bits ++ List.replicate m true)) = Lanes.expand (lineOf lead cycles bits) := by
  rw [expand_lineOf, expand_lineOf, List.flatMap_append, flatMap_replicate_true, List.length_append, List.length_replicate]
  simp only [List.append_assoc]
  rw [List.replicate_append_replicate]
  congr 3
  rw [Nat.mul_add] at h ⊢
  omega

/-! ## Words and bits -/

/-- The number that two lists of bits give one after the other: that of the first, moved up by the
length of the second, plus that of the second. -/
theorem bitsToNat_append (l m : List Bool) : bitsToNat (l ++ m) = bitsToNat l * 2 ^ m.length + bitsToNat m := by
  have h : ∀ (m : List Bool) (n : Nat), m.foldl (fun n b => 2 * n + (if b then 1 else 0)) n = n * 2 ^ m.length + bitsToNat m := by
    intro m
    induction m with
    | nil => intro n; simp [bitsToNat]
    | cons b m ih =>
        intro n
        rw [List.foldl_cons, ih, show bitsToNat (b :: m) =
          (b :: m).foldl (fun n b => 2 * n + (if b then 1 else 0)) 0 from rfl, List.foldl_cons, ih, List.length_cons, Nat.pow_succ]
        simp only [Nat.mul_zero, Nat.zero_add]
        rw [Nat.add_mul, Nat.add_assoc, Nat.mul_comm 2 n, Nat.mul_assoc, Nat.mul_comm 2]
  rw [bitsToNat, List.foldl_append, h]; rfl

/-- `n` bits give a number below `2 ^ n`. -/
theorem bitsToNat_lt (l : List Bool) : bitsToNat l < 2 ^ l.length := by
  induction l with
  | nil => simp [bitsToNat]
  | cons b l ih =>
      rw [show b :: l = [b] ++ l from rfl, bitsToNat_append, List.length_append]
      have : bitsToNat [b] ≤ 1 := by cases b <;> simp [bitsToNat]
      rw [List.length_singleton, Nat.add_comm 1, Nat.pow_succ]
      have := Nat.mul_le_mul_right (2 ^ l.length) this
      omega

/-- The bits of a bit vector are its first bit and then the others. -/
theorem msbBits_cons {w : Nat} (v : BitVec (w + 1)) : msbBits v = v.getLsbD w :: msbBits (v.setWidth w) := by
  rw [msbBits, List.range_succ_eq_map, List.map_cons, List.map_map, msbBits]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.mp hi
  simp only [Function.comp_def, BitVec.getLsbD_setWidth]
  rw [show w + 1 - 1 - (i + 1) = w - 1 - i by omega]
  simp; omega

/-- The bits of the number that `l` gives are `l` again. -/
theorem msbBits_bitsToNat : ∀ l : List Bool, msbBits (BitVec.ofNat l.length (bitsToNat l)) = l
  | [] => rfl
  | b :: l => by
      have ih := msbBits_bitsToNat l
      have e : bitsToNat (b :: l) = b.toNat * 2 ^ l.length + bitsToNat l := by
        rw [show b :: l = [b] ++ l from rfl, bitsToNat_append]; cases b <;> rfl
      have hlt := bitsToNat_lt l
      show msbBits (BitVec.ofNat (l.length + 1) (bitsToNat (b :: l))) = _
      rw [msbBits_cons, e]
      congr 1
      · rw [BitVec.getLsbD_ofNat]
        simp only [Nat.lt_add_one, decide_true, Bool.true_and]
        rw [Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hlt]
        cases b <;> simp
      · have : (BitVec.ofNat (l.length + 1) (b.toNat * 2 ^ l.length + bitsToNat l)).setWidth l.length =
            BitVec.ofNat l.length (bitsToNat l) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_succ _)), Nat.add_comm, Nat.add_mul_mod_self_right]
        rw [this, ih]

/-- The bits of the words that `packWords` makes are the list, filled up with ones to a whole number
of words. -/
theorem flatMap_packWords (bits : List Bool) : ∀ n, n = (bits.length + 31) / 32 →
    (packWords bits).flatMap msbBits = bits ++ List.replicate (32 * n - bits.length) true := by
  have key : ∀ (n : Nat) (bits : List Bool), n = (bits.length + 31) / 32 →
      ((List.range n).map fun i =>
        BitVec.ofNat 32 (bitsToNat ((bits.drop (32 * i)).take 32 ++
          List.replicate (32 - ((bits.drop (32 * i)).take 32).length) true))).flatMap msbBits =
        bits ++ List.replicate (32 * n - bits.length) true := by
    intro n
    induction n with
    | zero => intro bits h; have : bits.length = 0 := by omega
              rw [List.length_eq_zero_iff] at this; subst this; rfl
    | succ n ih =>
        intro bits h
        have h' := ih (bits.drop 32) (by rw [List.length_drop]; omega)
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.flatMap_cons]
        have hw : ∀ l : List Bool, l.length = 32 → msbBits (BitVec.ofNat 32 (bitsToNat l)) = l := by
          intro l hl
          have := msbBits_bitsToNat l
          rwa [hl] at this
        rw [hw _ (by simp only [List.length_append, List.length_replicate, List.length_take, List.length_drop]; omega)]
        have hf : ((fun i => BitVec.ofNat 32 (bitsToNat ((bits.drop (32 * i)).take 32 ++
              List.replicate (32 - ((bits.drop (32 * i)).take 32).length) true))) ∘ Nat.succ) =
            fun i => BitVec.ofNat 32 (bitsToNat (((bits.drop 32).drop (32 * i)).take 32 ++
              List.replicate (32 - (((bits.drop 32).drop (32 * i)).take 32).length) true)) := by
          funext i
          simp only [Function.comp_def, List.drop_drop, Nat.succ_eq_add_one, show 32 * (i + 1) = 32 + 32 * i by omega]
        rw [hf, h', Nat.mul_zero, List.drop_zero, List.length_drop]
        by_cases hn : 32 ≤ bits.length
        · rw [List.length_take, Nat.min_eq_left hn, Nat.sub_self, List.replicate_zero, List.append_nil, ← List.append_assoc,
            List.take_append_drop]
          congr 2; omega
        · rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega)]
          simp only [List.nil_append, List.append_assoc, List.replicate_append_replicate]
          congr 2; omega
  intro n h
  subst h
  exact key _ bits rfl

/-- Changing the values of runs does not change their cycles. -/
theorem cycles_mapRuns {α β : Type _} (f : α → β) : ∀ r : List (Nat × α), Lanes.cycles (Lanes.mapRuns f r) = Lanes.cycles r
  | [] => rfl
  | x :: r => congrArg (x.1 + ·) (cycles_mapRuns f r)

/-- `lineOf` has `cycles` cycles, as long as the bits fit in. -/
theorem cycles_lineOf {lead cycles : Nat} (bits : List Bool) (h : lead + canBitCycles * bits.length ≤ cycles) :
    Lanes.cycles (lineOf lead cycles bits) = cycles := by
  have e : ∀ (bits : List Bool) (r : List (Nat × Bool)),
      Lanes.cycles (bits.map (fun x => (canBitCycles, x)) ++ r) = canBitCycles * bits.length + Lanes.cycles r := by
    intro bits r
    induction bits with
    | nil => simp
    | cons b bits ih =>
        show canBitCycles + Lanes.cycles (bits.map (fun x => (canBitCycles, x)) ++ r) = _
        rw [ih, List.length_cons, Nat.mul_succ]; omega
  show lead + Lanes.cycles (bits.map (fun x => (canBitCycles, x)) ++ [(cycles - lead - canBitCycles * bits.length, true)]) = _
  rw [e]
  show lead + (canBitCycles * bits.length + (cycles - lead - canBitCycles * bits.length + 0)) = _
  omega

/-! ## The node on the levels of a frame -/

/-- The levels the node leaves on CAN_RX, and the node afterwards, when CAN_TX has the levels `l`. -/
def nodeRun : CanNode → List Bool → List Bool × CanNode
  | m, [] => ([], m)
  | m, x :: l =>
      ((x && !(m.step (x && !m.driveLow)).driveLow) :: (nodeRun (m.step (x && !m.driveLow)) l).1,
        (nodeRun (m.step (x && !m.driveLow)) l).2)

/-- A run of the node over two stretches of levels: it goes on with the second where the first has
left it. -/
theorem nodeRun_append : ∀ (l l' : List Bool) (m : CanNode), nodeRun m (l ++ l') =
    ((nodeRun m l).1 ++ (nodeRun (nodeRun m l).2 l').1, (nodeRun (nodeRun m l).2 l').2)
  | [], _, _ => rfl
  | x :: l, l', m => by rw [List.cons_append, nodeRun, nodeRun_append l l']; rfl

/-- The node of the scenarios in any state. The arguments are its registers. -/
def nodeAt (bp : Bool) (id : Nat) (ac : Bool) (ph ds rn : Nat) (lb : Bool) (dl : Nat) (de dr : Bool) (ak : Nat) : CanNode :=
  ⟨canTxPin, canRxPin, canBitCycles, canSamplePoint, bp, id, ac, ph, ds, rn, lb, dl, de, dr, ak⟩

/-- In the cycles of a bit other than the first one and the sample, the node only counts, and it
goes on driving what it drives. -/
theorem nodeRun_quiet (x : Bool) (id ds rn : Nat) (lb : Bool) (dl : Nat) (de dr : Bool) (ak : Nat) : ∀ (k ph : Nat) (bp : Bool),
    ph + k < 25 → (12 ≤ ph ∨ ph + k < 12) → nodeRun (nodeAt bp id true ph ds rn lb dl de dr ak) (List.replicate k x) =
      (List.replicate k (x && !dr), nodeAt (if k = 0 then bp else x && !dr) id true (ph + k) ds rn lb dl de dr ak)
  | 0, ph, bp, _, _ => rfl
  | k + 1, ph, bp, h1, h2 => by
      have e : (nodeAt bp id true ph ds rn lb dl de dr ak).step (x && !(nodeAt bp id true ph ds rn lb dl de dr ak).driveLow) =
          nodeAt (x && !dr) id true (ph + 1) ds rn lb dl de dr ak := by
        simp [nodeAt, CanNode.step, canBitCycles, canSamplePoint, show ph ≠ 24 by omega, show ph ≠ 11 by omega]
      rw [List.replicate_succ, nodeRun, e, nodeRun_quiet x id ds rn lb dl de dr ak k (ph + 1) _ (by omega) (by omega)]
      rw [List.replicate_succ, show ph + 1 + k = ph + (k + 1) by omega]
      cases k <;> simp [nodeAt]

/-- A whole bit for the node, put together from what it does in the first cycle and at the sample. -/
theorem nodeRun_bit (x : Bool) {id ds rn ds' rn' dl dl' ak : Nat} {lb lb' de de' dr dr' : Bool} {bp : Bool}
    (h0 : (nodeAt bp id true 24 ds rn lb dl de dr ak).step (x && !dr) = nodeAt (x && !dr) id true 0 ds rn lb dl de dr' ak)
    (hs : ∀ bp, (nodeAt bp id true 11 ds rn lb dl de dr' ak).step (x && !dr') =
      nodeAt (x && !dr') id true 12 ds' rn' lb' dl' de' dr' ak) :
    nodeRun (nodeAt bp id true 24 ds rn lb dl de dr ak) (List.replicate canBitCycles x) =
      (List.replicate canBitCycles (x && !dr'), nodeAt (x && !dr') id true 24 ds' rn' lb' dl' de' dr' ak) := by
  have one : ∀ (m m' : CanNode) (d : Bool), m.driveLow = d → m.step (x && !d) = m' → nodeRun m [x] = ([x && !m'.driveLow], m') := by
    intro m m' d hd h; subst hd; rw [nodeRun, h]; rfl
  rw [show List.replicate canBitCycles x = [x] ++ (List.replicate 11 x ++ ([x] ++ List.replicate 12 x)) from rfl,
    nodeRun_append, one _ _ dr rfl h0, nodeRun_append, nodeRun_quiet x _ _ _ _ _ _ _ _ 11 0 _ (by decide) (by decide),
    nodeRun_append, one _ _ dr' rfl (hs _), nodeRun_quiet x _ _ _ _ _ _ _ _ 12 12 _ (by decide) (by decide)]
  rfl

/-- From the length code to the CRC delimiter the node lets the frame pass. After that it has seen
all of it, and no stuff bit is due. -/
theorem nodeRun_stuffed (id dl ak : Nat) : ∀ (bits : List Bool) (run : Nat) (last bp : Bool) (ds : Nat), run ≠ 5 → 19 ≤ ds →
    ds + bits.length = 34 + 8 * min dl 8 → ∃ bp' run' last', run' ≠ 5 ∧
      nodeRun (nodeAt bp id true 24 ds run last dl false false ak) ((stuffFrom bits run last).flatMap (List.replicate canBitCycles)) =
        ((stuffFrom bits run last).flatMap (List.replicate canBitCycles),
          nodeAt bp' id true 24 (34 + 8 * min dl 8) run' last' dl false false ak)
  | [], run, last, bp, ds, h, _, hl => ⟨bp, run, last, h, by
      simp only [List.length_nil, Nat.add_zero] at hl
      simp [stuffFrom, h, nodeRun, hl]⟩
  | b :: bits, run, last, bp, ds, h, hd, hl => by
      rw [List.length_cons] at hl
      have hlt : ds < 34 + 8 * min dl 8 := by omega
      have h1 := nodeRun_bit b (id := id) (ds := ds) (rn := run) (ds' := ds + 1) (rn' := runAfter run last b) (dl := dl) (dl' := dl)
        (ak := ak) (lb := last) (lb' := b) (de := false) (de' := false) (dr := false) (dr' := false) (bp := bp)
        (by simp [nodeAt, CanNode.step, canBitCycles])
        (by intro bp; simp [nodeAt, CanNode.step, canBitCycles, canSamplePoint, hlt, h, show ¬ ds < 19 by omega, runAfter])
      rw [show (b && !false) = b by simp] at h1
      by_cases h5 : runAfter run last b = 5
      · match bits, hl with
        | [], hl =>
          have he : ds + 1 = 34 + 8 * min dl 8 := by simpa using hl
          have h2 := nodeRun_bit (!b) (id := id) (ds := ds + 1) (rn := 5) (ds' := ds + 1) (rn' := 0) (dl := dl) (dl' := dl)
            (ak := ak) (lb := b) (lb' := b) (de := false) (de' := false) (dr := false) (dr' := false) (bp := b)
            (by simp [nodeAt, CanNode.step, canBitCycles])
            (by intro bp; simp [nodeAt, CanNode.step, canBitCycles, canSamplePoint, he])
          rw [show (!b && !false) = !b by simp] at h2
          refine ⟨!b, 0, b, by decide, ?_⟩
          simp only [stuffFrom, h, h5, ite_false, ite_true, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          rw [nodeRun_append, h1, h5, h2, he]
        | c :: bits, hl =>
          rw [List.length_cons] at hl
          have h2 := nodeRun_bit (!b) (id := id) (ds := ds + 1) (rn := 5) (ds' := ds + 1) (rn' := 1) (dl := dl) (dl' := dl)
            (ak := ak) (lb := b) (lb' := !b) (de := false) (de' := false) (dr := false) (dr' := false) (bp := b)
            (by simp [nodeAt, CanNode.step, canBitCycles])
            (by intro bp; simp [nodeAt, CanNode.step, canBitCycles, canSamplePoint, show ds + 1 < 34 + 8 * min dl 8 by omega])
          rw [show (!b && !false) = !b by simp] at h2
          obtain ⟨bp', run', last', h3, h4⟩ := nodeRun_stuffed id dl ak (c :: bits) 1 (!b) (!b) (ds + 1) (by decide) (by omega)
            (by rw [List.length_cons]; omega)
          refine ⟨bp', run', last', h3, ?_⟩
          rw [show stuffFrom (b :: c :: bits) run last = b :: (!b) :: stuffFrom (c :: bits) 1 (!b) by
            rw [stuffFrom, ite_eq_right h, h5, stuffFrom_five]]
          simp only [List.flatMap_cons] at h4 ⊢
          rw [nodeRun_append, h1, h5, nodeRun_append, h2, h4]
      · obtain ⟨bp', run', last', h3, h4⟩ := nodeRun_stuffed id dl ak bits (runAfter run last b) b b (ds + 1) h5 (by omega) (by omega)
        refine ⟨bp', run', last', h3, ?_⟩
        rw [stuffFrom, ite_eq_right h, List.flatMap_cons, nodeRun_append, h1, h4]

/-- While the bus is recessive, an idle node stays idle and drives nothing. -/
theorem nodeRun_idle (ds rn : Nat) (lb : Bool) (dl : Nat) (de : Bool) (ak : Nat) : ∀ (k id ph : Nat) (bp : Bool),
    ∃ id' bp', nodeRun (nodeAt bp id false ph ds rn lb dl de false ak) (List.replicate k true) =
      (List.replicate k true, nodeAt bp' id' false ph ds rn lb dl de false ak)
  | 0, id, ph, bp => ⟨id, bp, rfl⟩
  | k + 1, id, ph, bp => by
      obtain ⟨id', bp', h⟩ := nodeRun_idle ds rn lb dl de ak k (id + 1) ph true
      refine ⟨id', bp', ?_⟩
      have e : (nodeAt bp id false ph ds rn lb dl de false ak).step (true && !(nodeAt bp id false ph ds rn lb dl de false ak).driveLow) =
          nodeAt true (id + 1) false ph ds rn lb dl de false ak := by
        simp [nodeAt, CanNode.step]
      rw [List.replicate_succ, nodeRun, e, h]
      rfl

/-- After the CRC the node waits for the delimiter, pulls CAN_RX low for the next bit and counts the
frame. -/
theorem nodeRun_ack (id dl ak run : Nat) (last bp : Bool) (h : run ≠ 5) (k : Nat) :
    ∃ m, m.acks = ak + 1 ∧ nodeRun (nodeAt bp id true 24 (34 + 8 * min dl 8) run last dl false false ak)
      (List.replicate canBitCycles true ++ (List.replicate canBitCycles true ++ List.replicate (k + 1) true)) =
        (List.replicate canBitCycles true ++ (List.replicate canBitCycles false ++ List.replicate (k + 1) true), m) := by
  have h1 := nodeRun_bit true (id := id) (ds := 34 + 8 * min dl 8) (rn := run) (ds' := 34 + 8 * min dl 8) (rn' := run) (dl := dl)
    (dl' := dl) (ak := ak) (lb := last) (lb' := last) (de := false) (de' := true) (dr := false) (dr' := false) (bp := bp)
    (by simp [nodeAt, CanNode.step, canBitCycles]) (by intro bp; simp [nodeAt, CanNode.step, canBitCycles, canSamplePoint, h])
  have h2 := nodeRun_bit true (id := id) (ds := 34 + 8 * min dl 8) (rn := run) (ds' := 34 + 8 * min dl 8) (rn' := run) (dl := dl)
    (dl' := dl) (ak := ak) (lb := last) (lb' := last) (de := true) (de' := true) (dr := false) (dr' := true) (bp := true)
    (by simp [nodeAt, CanNode.step, canBitCycles]) (by intro bp; simp [nodeAt, CanNode.step, canBitCycles, canSamplePoint, h])
  obtain ⟨id', bp', h3⟩ := nodeRun_idle (34 + 8 * min dl 8) run last dl true (ak + 1) k id 0 false
  refine ⟨nodeAt bp' id' false 0 (34 + 8 * min dl 8) run last dl true false (ak + 1), rfl, ?_⟩
  have e : (nodeAt false id true 24 (34 + 8 * min dl 8) run last dl true true ak).step
      (true && !(nodeAt false id true 24 (34 + 8 * min dl 8) run last dl true true ak).driveLow) =
        nodeAt false id false 0 (34 + 8 * min dl 8) run last dl true false (ak + 1) := by
    simp [nodeAt, CanNode.step, canBitCycles]
  rw [nodeRun_append, h1, nodeRun_append]
  simp only [Bool.not_false, Bool.and_true, Bool.not_true, Bool.and_false] at h1 h2 ⊢
  rw [h2]
  dsimp only
  rw [List.replicate_succ, nodeRun, e, h3]
  rfl

/-! ## A node in the place of a stimulus -/

/-- The levels from outside with CAN_RX at `x` and every other pin high. -/
def rxLevel (x : Bool) : BitVec 20 := if x then BitVec.allOnes 20 else BitVec.allOnes 20 ^^^ ((1 : BitVec 20) <<< canRxPin)

/-- In `rxLevel x` CAN_RX has the level `x`, and every other pin is high. -/
theorem getLsbD_rxLevel (x : Bool) {i : Nat} (hi : i < 20) : (rxLevel x).getLsbD i = if i = canRxPin then x else true := by
  have h : ∀ x : Bool, ∀ i : Fin 20, (rxLevel x).getLsbD i = if (i : Nat) = canRxPin then x else true := by decide
  exact h x ⟨i, hi⟩

/-- The node is on the same pins after a step. -/
theorem step_pins (m : CanNode) (x : Bool) : (m.step x).tx = m.tx ∧ (m.step x).rx = m.rx := by
  unfold CanNode.step
  dsimp only
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

/-- The node is on the same pins after a run. -/
theorem nodeRun_pins : ∀ (l : List Bool) (m : CanNode), (nodeRun m l).2.tx = m.tx ∧ (nodeRun m l).2.rx = m.rx
  | [], _ => ⟨rfl, rfl⟩
  | x :: l, m => by
      have h1 := nodeRun_pins l (m.step (x && !m.driveLow))
      have h2 := step_pins m (x && !m.driveLow)
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- The node leaves one level on CAN_RX for each cycle. -/
theorem length_nodeRun : ∀ (l : List Bool) (m : CanNode), (nodeRun m l).1.length = l.length
  | [], _ => rfl
  | x :: l, m => by rw [nodeRun, List.length_cons, length_nodeRun l, List.length_cons]

/-- In a cycle in which a stimulus has the level that the node leaves on CAN_RX, the pads are the
same with the one as with the other. -/
theorem pads_node (m : CanNode) (ht : m.tx = canTxPin) (hr : m.rx = canRxPin) (s : List (Nat × BitVec 20)) (c : Nat) (o : ChipOut)
    (h : Lanes.extAt s c = rxLevel (Lanes.pinOf canTxPin o && !(m.step (Lanes.pinOf canTxPin o && !m.driveLow)).driveLow)) :
    (Env.canNode m).pads c o =
      (((Env.stimulus s).pads c o).1, .canNode (m.step (Lanes.pinOf canTxPin o && !m.driveLow))) := by
  have e1 : drivenLevel o canTxPin = Lanes.pinOf canTxPin o := rfl
  have e2 : (decide (drivenLevel o m.tx = true ∧ ¬m.driveLow = true)) = (Lanes.pinOf canTxPin o && !m.driveLow) := by
    rw [ht, e1]; cases Lanes.pinOf canTxPin o <;> cases m.driveLow <;> rfl
  unfold Env.pads
  dsimp only
  rw [e2]
  refine Prod.ext ?_ rfl
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  dsimp only
  rw [Lanes.getLsbD_pads _ hi, Lanes.getLsbD_pads _ hi]
  have hx : (s.filter (fun (c', _) => c' ≤ c)).foldl (fun _ (_, v) => v) (BitVec.allOnes 20) = Lanes.extAt s c := rfl
  rw [hx, h, getLsbD_rxLevel _ hi, hr, ht, e1]
  apply decide_eq_decide.mpr
  by_cases h18 : i = canRxPin
  · subst h18
    simp [canRxPin]
  · simp only [h18, ite_false, drivenLevel, ge_iff_le]
    by_cases h8 : i < 8
    · simp only [h8, true_and, ite_true]; split <;> simp [show ¬ 8 ≤ i by omega]
    · simp only [h8, false_and, ite_false, show 8 ≤ i by omega, true_and]

/-- A run with a stimulus has one row for each cycle, and the stimulus is still there at the end. -/
theorem run_stim (st : ChipState) (s : List (Nat × BitVec 20)) (host : Lanes.Host) : ∀ N : Nat,
    ((Lanes.World.mk st (.stimulus s) host).run N).1.length = N ∧ ((Lanes.World.mk st (.stimulus s) host).run N).2.env = .stimulus s
  | 0 => ⟨rfl, rfl⟩
  | N + 1 => by
      obtain ⟨h1, h2⟩ := run_stim st s host N
      rw [Lanes.World.run]
      refine ⟨by simp [h1], ?_⟩
      show (((Lanes.World.mk st (.stimulus s) host).run N).2.env.pads N _).2 = _
      rw [h2]
      rfl

/-- **A node can take the place of a stimulus** that has the levels the node leaves on CAN_RX. -/
theorem run_node (st : ChipState) (host : Lanes.Host) (s : List (Nat × BitVec 20)) (m : CanNode) (ht : m.tx = canTxPin)
    (hr : m.rx = canRxPin) : ∀ (N : Nat) (l : List Bool),
      ((Lanes.World.mk st (.stimulus s) host).run N).1.map (fun x => Lanes.pinOf canTxPin x.1) = l →
      (∀ c < N, Lanes.extAt s c = rxLevel ((nodeRun m l).1.getD c true)) →
      (Lanes.World.mk st (.canNode m) host).run N = (((Lanes.World.mk st (.stimulus s) host).run N).1,
          ⟨((Lanes.World.mk st (.stimulus s) host).run N).2.st, .canNode (nodeRun m l).2,
            ((Lanes.World.mk st (.stimulus s) host).run N).2.host⟩)
  | 0, l, hl, _ => by subst hl; rfl
  | N + 1, l, hl, h => by
      obtain ⟨h1, h2⟩ := run_stim st s host N
      have ih := run_node st host s m ht hr N _ rfl
      have e : (Lanes.World.mk st (.stimulus s) host).run (N + 1) =
          (((Lanes.World.mk st (.stimulus s) host).run N).1 ++ [(((Lanes.World.mk st (.stimulus s) host).run N).2.next N).1],
            (((Lanes.World.mk st (.stimulus s) host).run N).2.next N).2) := rfl
      have e' : (Lanes.World.mk st (.canNode m) host).run (N + 1) =
          (((Lanes.World.mk st (.canNode m) host).run N).1 ++ [(((Lanes.World.mk st (.canNode m) host).run N).2.next N).1],
            (((Lanes.World.mk st (.canNode m) host).run N).2.next N).2) := rfl
      rw [e] at hl ⊢
      rw [e']
      generalize (Lanes.World.mk st (.stimulus s) host).run N = w at *
      obtain ⟨tr, st', env', host'⟩ := w
      dsimp only at h1 h2 ih hl ⊢
      subst h2
      rw [List.map_append] at hl
      subst hl
      rw [nodeRun_append] at h ⊢
      dsimp only at h ⊢
      generalize hL : tr.map (fun x => Lanes.pinOf canTxPin x.1) = L at *
      have hLl : (nodeRun m L).1.length = N := by rw [length_nodeRun, ← hL, List.length_map, h1]
      have hp := nodeRun_pins L m
      have ih := ih (fun c hc => by
        rw [h c (by omega), List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD])
      have hN := h N (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hLl, Nat.sub_self] at hN
      generalize nodeRun m L = q at *
      obtain ⟨r, M⟩ := q
      rw [ih]
      have hpad := pads_node M (hp.1.trans ht) (hp.2.trans hr) s N st'.outputs hN
      simp only [Lanes.World.next, hpad]
      rfl

/-! ## Stimulus schedules with one entry per cycle -/

/-- The stimulus with the levels `f c` in cycle `c`, for `N` cycles. -/
def everyCycle (f : Nat → BitVec 20) (N : Nat) : List (Nat × BitVec 20) := (List.range N).map fun c => (c, f c)

/-- In cycle `c`, `everyCycle f N` has the levels `f c`. -/
theorem extAt_everyCycle (f : Nat → BitVec 20) : ∀ (N c : Nat), c < N → Lanes.extAt (everyCycle f N) c = f c
  | 0, c, h => by omega
  | N + 1, c, h => by
      have e : everyCycle f (N + 1) = everyCycle f N ++ [(N, f N)] := by simp [everyCycle, List.range_succ]
      by_cases hc : c < N
      · rw [← extAt_everyCycle f N c hc, e, Lanes.extAt, Lanes.extAt, List.filter_append]
        simp [show ¬ N ≤ c by omega]
      · obtain rfl : c = N := by omega
        rw [e, Lanes.extAt, List.filter_append, List.foldl_append]
        simp

/-- Runs of packed levels fit a stimulus (`Lanes.Fits`) if they have its levels in every cycle, in
lane `a`. -/
theorem fits_of_expand (s : List (Nat × BitVec 20)) (a : Nat) : ∀ (E : List (Nat × Nat)) (c : Nat),
    (∀ j < Lanes.cycles E, (Lanes.expand (Lanes.mapRuns (Lanes.get 20 · a) E)).getD j 0 = Lanes.extAt s (c + j)) → Lanes.Fits s a c E
  | [], _, _ => trivial
  | (k, X) :: E, c, h => by
      have hc : Lanes.cycles ((k, X) :: E) = k + Lanes.cycles E := rfl
      have e : Lanes.expand (Lanes.mapRuns (Lanes.get 20 · a) ((k, X) :: E)) =
        List.replicate k (Lanes.get 20 X a) ++ Lanes.expand (Lanes.mapRuns (Lanes.get 20 · a) E) := rfl
      rw [e] at h
      refine ⟨fun j hj => ?_, fits_of_expand s a E (c + k) fun j hj => ?_⟩
      · rw [← h j (by omega), List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hj)]
        simp [hj]
      · have := h (k + j) (by omega)
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), List.length_replicate, Nat.add_sub_cancel_left,
          ← List.getD_eq_getElem?_getD] at this
        rw [this, Nat.add_assoc]

/-! ## The run in every lane at once -/

/-- The line that sends the words `X` and `Y`, in every lane. -/
def lineOver (lead cycles u X Y : Nat) : List (Nat × Nat) :=
  (lead, u) :: ((List.range 32).map (fun k => (canBitCycles, (X >>> (31 - k)) &&& u)) ++
    (List.range 32).map fun k => (canBitCycles, (Y >>> (31 - k)) &&& u)) ++ [(cycles - lead - canBitCycles * 64, u)]

/-- In a lane, `lineOver` is the line that sends the two words of that lane. -/
theorem lineOver_at {n a : Nat} (ha : a < n) (lead cycles X Y : Nat) :
    Lanes.mapRuns (Lanes.flag · a) (lineOver lead cycles (Lanes.ones n) X Y) =
      lineOf lead cycles (msbBits (Lanes.get 32 X a) ++ msbBits (Lanes.get 32 Y a)) := by
  have h : ∀ W : Nat, ((List.range 32).map fun k => (canBitCycles, (W >>> (31 - k)) &&& Lanes.ones n)).map
      (fun x => (x.1, Lanes.flag x.2 a)) = (msbBits (Lanes.get 32 W a)).map fun x => (canBitCycles, x) := by
    intro W
    rw [msbBits, List.map_map, List.map_map]
    refine List.map_congr_left fun k _ => ?_
    simp only [Function.comp_def, Lanes.flag_and, Lanes.flag_ones ha, Bool.and_true]
    rw [Lanes.flag_shiftRight (w := 32) (by omega)]
  simp only [Lanes.mapRuns, lineOver, List.map_append, List.map_cons, List.map_nil, h, Lanes.flag_ones ha, lineOf]
  congr 2

/-- A line put on CAN_RX in every lane, with every other pin high. -/
def onRx (u : Nat) (L : List (Nat × Nat)) : List (Nat × Nat) :=
  Lanes.mapRuns (fun X => Lanes.setPin u (Lanes.rep u (0x7FFF : Word)) X canRxPin) L

/-- In a lane, `onRx` has the line of that lane on CAN_RX. -/
theorem onRx_at {n a : Nat} (ha : a < n) (L : List (Nat × Nat)) : Lanes.mapRuns (Lanes.get 20 · a) (onRx (Lanes.ones n) L) =
    Lanes.mapRuns rxLevel (Lanes.mapRuns (Lanes.flag · a) L) := by
  have h : ∀ X, Lanes.get 20 (Lanes.setPin (Lanes.ones n) (Lanes.rep (Lanes.ones n) (0x7FFF : Word)) X canRxPin) a =
      rxLevel (Lanes.flag X a) := by
    intro X
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [Lanes.getLsbD_get, Lanes.testBit_setPin ha _ X canRxPin hi, getLsbD_rxLevel _ hi]
    simp only [hi, decide_true, Bool.true_and]
    split
    · rfl
    · have h1 : ∀ i : Fin 32, (0x7FFF : Word).getLsbD i = decide ((i : Nat) < 15) := by decide
      simp only [drivenLevel, Lanes.outAt, Lanes.getLsbD_field]
      split
      · rw [Lanes.testBit_rep (by decide) (by omega) ha, h1 ⟨15 + i, by omega⟩]; simp
      · split
        · rw [Lanes.testBit_rep (by decide) (by omega) ha, h1 ⟨8 + (i - 8), by omega⟩]
          simp; omega
        · rfl
  simp only [Lanes.mapRuns, onRx, List.map_map, Function.comp_def, h]

/-- The transmitter in every lane at once. `start` gives the chip and the host that a run starts
with, from the first three of the words `Ws`. For every `x` in `runs` there is a run with the levels
`x.1` from outside, and the check is that CAN_TX has the levels `T` and that one word, `x.2`, is in
the RX FIFO at the end. `F` is the part of the chip that the lanes share. -/
def canCheck (n : Nat) (F : ChipState) (start : Nat → List Nat → Lanes.Chip × Lanes.Hosts) (Ws : List Nat)
    (runs : List ((Nat → List Nat → List (Nat × Nat)) × Word)) (T : Nat → List Nat → List (Nat × Nat)) : Bool :=
  Lanes.force (Lanes.ones n) fun u => Lanes.forceList Ws fun Ws => Lanes.forceSpine (Lanes.program F) fun prog =>
  Lanes.forceThreads [⟨u, (start u Ws).1, .stim, (start u Ws).2⟩] fun ts =>
  runs.all fun x => Lanes.forceSegs (x.1 u Ws) fun E => Lanes.runOver u F prog E 0 ts [] fun ts R => match ts with
    | [t] => t.lanes == u && t.chip.m0.rx == [Lanes.rep u x.2] &&
        Lanes.squash (Lanes.mapRuns (fun x : Nat × Nat => (x.1 >>> canTxPin) &&& u) R.reverse) == Lanes.squash (T u Ws)
    | _ => false

-- only the kernel evaluates a check
attribute [irreducible] canCheck

/-- **What `canCheck` says about lane `a`**, for a stimulus that has the levels `E` in that lane. -/
theorem canCheck_sound {n a : Nat} (ha : a < n) {F : ChipState} {start : Nat → List Nat → Lanes.Chip × Lanes.Hosts} {Ws : List Nat}
    {E T : Nat → List Nat → List (Nat × Nat)} {v : Word} {runs : List ((Nat → List Nat → List (Nat × Nat)) × Word)}
    (h : canCheck n F start Ws runs T = true) (hE : (E, v) ∈ runs) {st : ChipState} {host : Lanes.Host}
    (hst : (start (Lanes.ones n) Ws).1.at F a = st) (hh : (start (Lanes.ones n) Ws).2.at a = host)
    {s : List (Nat × BitVec 20)} (hs : Lanes.Fits s a 0 (E (Lanes.ones n) Ws)) :
    ((Lanes.World.mk st (.stimulus s) host).run (Lanes.cycles (E (Lanes.ones n) Ws))).1.map
        (fun x => Lanes.pinOf canTxPin x.1) = Lanes.expand (Lanes.mapRuns (Lanes.flag · a) (T (Lanes.ones n) Ws)) ∧
      (((Lanes.World.mk st (.stimulus s) host).run (Lanes.cycles (E (Lanes.ones n) Ws))).2.st.sm 0).rx.data = [v] := by
  unfold canCheck at h
  simp only [Lanes.force_eq, Lanes.forceList_eq, Lanes.forceSpine_eq, Lanes.forceThreads_eq, Lanes.forceSegs_eq] at h
  have h := List.all_eq_true.mp h _ hE
  dsimp only at h
  obtain ⟨ts, R, h1, h2⟩ := Lanes.runOver_right ha F (fun _ => s) (Lanes.World.mk st (.stimulus s) host)
    (fun ts R => match ts with
      | [t] => t.lanes == Lanes.ones n && t.chip.m0.rx == [Lanes.rep (Lanes.ones n) v] &&
          Lanes.squash (Lanes.mapRuns (fun x : Nat × Nat => (x.1 >>> canTxPin) &&& Lanes.ones n) R.reverse) ==
            Lanes.squash (T (Lanes.ones n) Ws)
      | _ => false)
    (E (Lanes.ones n) Ws) 0 [⟨Lanes.ones n, (start (Lanes.ones n) Ws).1, .stim, (start (Lanes.ones n) Ws).2⟩] []
  rw [h1] at h
  have h3 := h2 (by
    intro t ht _
    obtain rfl := List.mem_singleton.mp ht
    rw [Lanes.Thread.at, hst, hh]
    rfl) hs
  split at h
  · rename_i t
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h4, h5⟩, h6⟩ := h
    have h7 := h3 t (by simp) (by rw [h4]; exact Lanes.flag_ones ha)
    rw [Nat.zero_add] at h7
    rw [h7]
    constructor
    · have h8 := congrArg (List.map (Lanes.flag · a)) (Lanes.expand_congr h6)
      rw [Lanes.map_expand, Lanes.map_expand] at h8
      rw [← h8]
      dsimp only
      rw [Lanes.map_expand]
      congr 1
      simp only [Lanes.mapRuns, Lanes.laneRows, List.map_map]
      refine List.map_congr_left fun x _ => ?_
      simp only [Function.comp_def, Lanes.flag_and, Lanes.flag_ones ha, Bool.and_true]
      rw [Lanes.flag_shiftRight (w := 32) (by decide), Lanes.getLsbD_get]
      show (Prod.fst x, (Lanes.field 7 x.2.1 a 8).getLsbD 5) = _
      rw [Lanes.getLsbD_field]
      rfl
    · show ((t.chip.at F a).sm 0).rx.data = [v]
      have : (t.chip.at F a).sm 0 = (t.chip.mach 0).at a := Lanes.Chip.sm_at F t.chip 0 a
      rw [this]
      show t.chip.m0.rx.map (Lanes.get 32 · a) = [v]
      rw [h5]
      simp [Lanes.get_rep (by decide : 32 ≤ 64) ha]
  · simp at h

/-- A line put on CAN_RX still has `cycles` cycles. -/
theorem cycles_onRx {n a : Nat} (ha : a < n) {lead cycles : Nat} (hc : lead + canBitCycles * 64 ≤ cycles) (X Y : Nat) :
    Lanes.cycles (onRx (Lanes.ones n) (lineOver lead cycles (Lanes.ones n) X Y)) = cycles := by
  rw [onRx, cycles_mapRuns, ← cycles_mapRuns (Lanes.flag · a), lineOver_at ha, cycles_lineOf]
  rw [List.length_append, length_msbBits, length_msbBits]; exact hc

/-! ## The frames of the theorems -/

/-- Stuffing can stop after any bit and go on from the state of the run (`runState`). -/
theorem stuffFrom_append (y : List Bool) : ∀ (x : List Bool) (run : Nat) (last : Bool), run ≠ 5 →
    stuffFrom (x ++ y) run last = stuffFrom x run last ++ stuffFrom y (runState x run last).1 (runState x run last).2
  | [], run, last, h => by simp [stuffFrom, runState, h]
  | b :: x, run, last, h => by
      rw [List.cons_append, stuffFrom, ite_eq_right h, stuffFrom, ite_eq_right h, runState]
      split
      · rename_i h5
        rw [h5, stuffFrom_five, stuffFrom_five, stuffFrom_append y x 1 _ (by decide)]; rfl
      · rename_i h5
        rw [stuffFrom_append y x _ _ h5]; rfl

/-- Stuffing only adds bits. -/
theorem le_length_stuffFrom : ∀ (bits : List Bool) (run : Nat) (last : Bool), bits.length ≤ (stuffFrom bits run last).length
  | [], _, _ => Nat.zero_le _
  | b :: bits, run, last => by
      rw [stuffFrom]
      split
      · have := le_length_stuffFrom bits (runAfter 1 (!last) b) b
        simp only [List.length_cons]; omega
      · have := le_length_stuffFrom bits (runAfter run last b) b
        simp only [List.length_cons]; omega

/-- What every frame of the theorems starts with: SOF, the identifier, RTR, IDE, r0 and the length
code. -/
def canHead : List Bool := [false] ++ msbBits canId ++ [false, false, false] ++ msbBits (1 : BitVec 4)

/-- The rest of what is stuffed in a frame: the payload and the CRC. -/
def canTail (b : BitVec 8) : List Bool := msbBits b ++ msbBits (crc15 (canBody canId [b]))

/-- The head of the stuffed frame is the same for every payload. -/
theorem canStuffed_eq (b : BitVec 8) : canStuffed canId [b] = stuffFrom canHead 0 false ++ stuffFrom (canTail b) 1 true := by
  have h : canBody canId [b] ++ msbBits (crc15 (canBody canId [b])) = canHead ++ canTail b := by
    have : canBody canId [b] = canHead ++ msbBits b := by
      rw [canBody, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl
    rw [canTail, ← List.append_assoc, ← this]
  show stuffBits (canBody canId [b] ++ msbBits (crc15 (canBody canId [b]))) = _
  rw [stuffBits_eq, h, stuffFrom_append _ _ _ _ (by decide)]
  rfl

/-- The payload has eight bits and the CRC has fifteen. -/
theorem length_canTail (b : BitVec 8) : (canTail b).length = 23 := by simp [canTail]

/-- From SOF to the CRC a frame has 43 to 48 bits, with the stuff bits. -/
theorem length_canStuffed (b : BitVec 8) : 43 ≤ (canStuffed canId [b]).length ∧ (canStuffed canId [b]).length ≤ 48 := by
  have h1 := le_length_stuffFrom (canTail b) 1 true
  have h2 := length_stuffFrom (canTail b) 1 true (by decide)
  have h3 : (stuffFrom canHead 0 false).length = 20 := by decide
  rw [length_canTail] at h1 h2
  rw [canStuffed_eq, List.length_append, h3]
  omega

/-- The frame as the node leaves it on CAN_RX: dominant in the ACK slot. -/
def canAcked (id : BitVec 11) (data : List (BitVec 8)) : List Bool :=
  canStuffed id data ++ [true, false, true] ++ List.replicate 7 true ++ List.replicate 3 true

/-- The node of `canNodeEnv` before the first cycle. -/
def canNodeStart : CanNode := nodeAt true (7 * canBitCycles) false 0 0 0 false 0 false false 0

/-- What a node sees on CAN_TX first: `lead` cycles of an idle line, and then the head of the frame. -/
def canLeadHead (lead : Nat) : List Bool := List.replicate lead true ++ (stuffFrom canHead 0 false).flatMap (List.replicate canBitCycles)

/-- Whether the node `m`, which has counted `ak` frames, takes `canLeadHead` for the start of a
frame and lets it pass. -/
def headSeen (m : CanNode) (lead ak : Nat) : Bool :=
  (nodeRun m (canLeadHead lead)).1 == canLeadHead lead &&
    Lanes.sameNode (nodeRun m (canLeadHead lead)).2 (nodeAt true 0 true 24 19 1 true 1 false false ak)

/-- **The node acknowledges every frame**: it leaves the frame on CAN_RX with the ACK slot dominant. -/
theorem nodeRun_frame {m : CanNode} {lead ak : Nat} (h : headSeen m lead ak = true) (cycles : Nat) (b : BitVec 8) : ∃ m', m'.acks = ak + 1 ∧
    nodeRun m (Lanes.expand (lineOf lead cycles (canFrame canId [b]))) = (Lanes.expand (lineOf lead cycles (canAcked canId [b])), m') := by
  obtain ⟨hl1, hl2⟩ := length_canStuffed b
  have h0 : nodeRun m (canLeadHead lead) = (canLeadHead lead, nodeAt true 0 true 24 19 1 true 1 false false ak) := by
    rw [headSeen, Bool.and_eq_true, beq_iff_eq] at h
    exact Prod.ext h.1 (Lanes.eq_of_sameNode h.2)
  obtain ⟨bp, run, last, h5, h⟩ := nodeRun_stuffed 0 1 ak (canTail b) 1 true true 19 (by decide) (by decide)
    (by rw [length_canTail]; rfl)
  obtain ⟨k, hk⟩ : ∃ k, k + 1 = canBitCycles + canBitCycles * (7 + 3) +
      (cycles - lead - canBitCycles * (canFrame canId [b]).length) :=
    ⟨canBitCycles + canBitCycles * (7 + 3) + (cycles - lead - canBitCycles * (canFrame canId [b]).length) - 1,
      Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ canBitCycles + canBitCycles * (7 + 3)) (Nat.le_add_right _ _))⟩
  obtain ⟨m', hm, ha⟩ := nodeRun_ack 0 1 ak run last bp h5 k
  have e : ∀ x : Bool, Lanes.expand (lineOf lead cycles
        (canStuffed canId [b] ++ [true, x, true] ++ List.replicate 7 true ++ List.replicate 3 true)) =
      canLeadHead lead ++ ((stuffFrom (canTail b) 1 true).flatMap (List.replicate canBitCycles) ++
          (List.replicate canBitCycles true ++ (List.replicate canBitCycles x ++ List.replicate (k + 1) true))) := by
    intro x
    have hx : (canStuffed canId [b] ++ [true, x, true] ++ List.replicate 7 true ++ List.replicate 3 true).length =
        (canFrame canId [b]).length := by simp [canFrame]
    rw [expand_lineOf, hx, hk, canStuffed_eq, canLeadHead]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, flatMap_replicate_true, List.append_assoc,
      List.replicate_append_replicate]
  refine ⟨m', hm, ?_⟩
  rw [canFrame, e true, canAcked, e false, nodeRun_append, h0]
  dsimp only
  rw [nodeRun_append, h]
  dsimp only
  rw [ha]

/-- 33 to 64 bits fill two words. -/
theorem length_packWords (bits : List Bool) (h : 32 < bits.length ∧ bits.length ≤ 64) : (packWords bits).length = 2 := by
  simp [packWords]; omega

/-- 33 to 64 bits, packed into two words and sent word by word, look the same on the line as the
bits themselves. The bits that fill up the second word are high, like the idle line. -/
theorem expand_packWords {lead cycles : Nat} (hc : lead + canBitCycles * 64 ≤ cycles) (bits : List Bool)
    (h : 32 < bits.length ∧ bits.length ≤ 64) :
    Lanes.expand (lineOf lead cycles (msbBits ((packWords bits).getD 0 0) ++ msbBits ((packWords bits).getD 1 0))) =
      Lanes.expand (lineOf lead cycles bits) := by
  have hl := length_packWords bits h
  have h1 := flatMap_packWords bits 2 (by omega)
  rw [← expand_lineOf_pad bits (64 - bits.length) (by rw [show bits.length + (64 - bits.length) = 64 by omega]; exact hc), ← h1]
  match packWords bits, hl with
  | [x, y], _ => simp

/-- Word `i` of a list of packed words, in lane `a`, is word `i` of that lane's list. -/
theorem get_getD (l : List Nat) (i a : Nat) : Lanes.get 32 (l.getD i 0) a = (l.map (Lanes.get 32 · a)).getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> simp

/-- The frame has 33 to 64 bits, with or without the acknowledge, so it takes two words. -/
theorem length_frames (b : BitVec 8) : (32 < (canFrame canId [b]).length ∧ (canFrame canId [b]).length ≤ 64) ∧
    (32 < (canAcked canId [b]).length ∧ (canAcked canId [b]).length ≤ 64) := by
  have := length_canStuffed b
  simp only [canFrame, canAcked, List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  omega

/-- The CRC register after the head of the frame, which is the same for every payload. -/
def canHeadCrc : BitVec 15 := 0x2DC1

/-- The head of the frame with its stuff bit, written out. -/
def canHeadStuffed : List Bool :=
  [false, false, false, true, false, false, true, false, false, false,
    true, true, false, false, false, false, false, true, false, true]

/-- The words for the payload byte `b`: the header, the frame, and the frame with the ACK slot
dominant. The part that is the same for every `b` is written out, and the frames are numbers, so
that the kernel has little to evaluate. -/
def canLane (b : BitVec 8) : List Word :=
  let s := canHeadStuffed ++ stuffFrom (msbBits b ++ msbBits ((msbBits b).foldl crc15Step canHeadCrc)) 1 true
  Lanes.force (62 - s.length) fun k => Lanes.force (bitsToNat s * 2 ^ (k + 2) + (2 ^ (k + 2) - 1)) fun n =>
    [canHeader (63 - k) k, BitVec.ofNat 32 (n / 2 ^ 32), BitVec.ofNat 32 n, BitVec.ofNat 32 ((n - 2 ^ k) / 2 ^ 32),
      BitVec.ofNat 32 (n - 2 ^ k)]

/-- `k` ones give the number `2 ^ k - 1`. -/
theorem bitsToNat_replicate : ∀ k : Nat, bitsToNat (List.replicate k true) = 2 ^ k - 1
  | 0 => rfl
  | k + 1 => by
      rw [List.replicate_succ', bitsToNat_append_one, bitsToNat_replicate k, Nat.pow_succ]
      have := Nat.two_pow_pos k
      simp only [Bool.toNat_true]; omega

/-- The two words of 33 to 64 bits, from the number `n` that the bits give when ones fill them up. -/
theorem packWords_eq (bits : List Bool) (h : 32 < bits.length ∧ bits.length ≤ 64) (n : Nat)
    (hn : bitsToNat (bits ++ List.replicate (64 - bits.length) true) = n) :
    packWords bits = [BitVec.ofNat 32 (n / 2 ^ 32), BitVec.ofNat 32 n] := by
  have e : bits ++ List.replicate (64 - bits.length) true = bits.take 32 ++ (bits.drop 32 ++ List.replicate (64 - bits.length) true) := by
    rw [← List.append_assoc, List.take_append_drop]
  have hl : (bits.drop 32 ++ List.replicate (64 - bits.length) true).length = 32 := by simp; omega
  have hlt := bitsToNat_lt (bits.drop 32 ++ List.replicate (64 - bits.length) true)
  rw [e, bitsToNat_append, hl] at hn
  rw [hl] at hlt
  have h2 : (bits.length + 31) / 32 = 2 := by omega
  have h3 : (bits.take 32).length = 32 := by simp; omega
  have h4 : (bits.drop 32).take 32 = bits.drop 32 := List.take_of_length_le (by simp; omega)
  rw [packWords, h2, show List.range 2 = [0, 1] from rfl]
  simp only [List.map_cons, List.map_nil, Nat.mul_zero, List.drop_zero, Nat.mul_one, h3, h4, Nat.sub_self, List.replicate_zero,
    List.append_nil, List.length_drop]
  rw [show 32 - (bits.length - 32) = 64 - bits.length by omega]
  subst hn
  congr 1
  · congr 1; omega
  · congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]; omega

/-- `canLane b` is what the encoder gives for `b`, and then the words of `canAcked`. -/
theorem canLane_eq (b : BitVec 8) : canLane b = canWords canId [b] ++ packWords (canAcked canId [b]) := by
  have hc : crc15 (canBody canId [b]) = (msbBits b).foldl crc15Step canHeadCrc := by
    have h1 : canBody canId [b] = canHead ++ msbBits b := by
      rw [canBody, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl
    have h2 : crc15 canHead = canHeadCrc := by decide
    rw [h1, crc15, List.foldl_append, ← h2, crc15]
  have hs : canStuffed canId [b] =
      canHeadStuffed ++ stuffFrom (msbBits b ++ msbBits ((msbBits b).foldl crc15Step canHeadCrc)) 1 true := by
    rw [canStuffed_eq, canTail, hc]; rfl
  obtain ⟨hf, ha⟩ := length_frames b
  obtain ⟨hl1, hl2⟩ := length_canStuffed b
  rw [canLane, ← hs]
  simp only [Lanes.force_eq]
  obtain ⟨k, hk⟩ : ∃ k, k = 62 - (canStuffed canId [b]).length := ⟨_, rfl⟩
  have hp : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_add, Nat.mul_comm]
  have h0 := Nat.two_pow_pos k
  have h64 : ((canFrame canId [b]).length + 31) / 32 * 32 = 64 := by omega
  have eF : canFrame canId [b] ++ List.replicate (64 - (canFrame canId [b]).length) true =
      canStuffed canId [b] ++ List.replicate (k + 2) true := by
    have hl : (canFrame canId [b]).length = (canStuffed canId [b]).length + 13 := by simp [canFrame]
    rw [hl, canFrame, show [true, true, true] = List.replicate 3 true from rfl]
    simp only [List.append_assoc, List.replicate_append_replicate]
    exact congrArg (fun m => canStuffed canId [b] ++ List.replicate m true) (by omega)
  have eA : canAcked canId [b] ++ List.replicate (64 - (canAcked canId [b]).length) true =
      canStuffed canId [b] ++ ([true, false] ++ List.replicate k true) := by
    have hl : (canAcked canId [b]).length = (canStuffed canId [b]).length + 13 := by simp [canAcked]
    rw [hl, canAcked, show [true, false, true] = [true, false] ++ List.replicate 1 true from rfl]
    simp only [List.append_assoc, List.replicate_append_replicate]
    exact congrArg (fun m => canStuffed canId [b] ++ ([true, false] ++ List.replicate m true)) (by omega)
  have hF := packWords_eq _ hf (bitsToNat (canStuffed canId [b]) * 2 ^ (k + 2) + (2 ^ (k + 2) - 1))
    (by rw [eF, bitsToNat_append, bitsToNat_replicate, List.length_replicate])
  have hA := packWords_eq _ ha (bitsToNat (canStuffed canId [b]) * 2 ^ (k + 2) + (2 ^ (k + 2) - 1) - 2 ^ k)
    (by rw [eA, bitsToNat_append, bitsToNat_append, bitsToNat_replicate, List.length_append, List.length_replicate,
          show [true, false].length = 2 from rfl, Nat.add_comm 2 k, show bitsToNat [true, false] = 2 from rfl, hp]
        omega)
  rw [canWords, h64, hF, hA, ← hk, show 63 - k = (canStuffed canId [b]).length + 1 by omega,
    show 64 - ((canStuffed canId [b]).length + 1) - 1 = k by omega]
  rfl

/-- The words of `canLane b` in lane `b`, for every payload byte. -/
def canCols : List Nat := Lanes.columns canLane 5

/-- Lane `b` of `canCols` holds the words for the payload byte `b`. -/
theorem canCols_at (b : BitVec 8) : canCols.map (Lanes.get 32 · b.toNat) = canWords canId [b] ++ packWords (canAcked canId [b]) := by
  have h := Lanes.columns_at canLane b
  have h5 : (canLane b).length = 5 := by
    obtain ⟨h1, h2⟩ := length_frames b
    rw [canLane_eq, List.length_append, length_packWords _ h2, canWords, List.length_cons, length_packWords _ h1]
  rwa [h5, canLane_eq] at h

/-- Lane `b` of `canCols`, part by part: the three words for the transmitter, the bits of the frame
among them, and the levels on CAN_RX. -/
theorem canCols_get (b : BitVec 8) : (canCols.map (Lanes.get 32 · b.toNat)).take 3 = canWords canId [b] ∧
    (∀ i, i < 2 → Lanes.get 32 (canCols.getD (i + 1) 0) b.toNat = (packWords (canFrame canId [b])).getD i 0) ∧
    ∀ i, i < 2 → Lanes.get 32 (canCols.getD (i + 3) 0) b.toNat = (packWords (canAcked canId [b])).getD i 0 := by
  obtain ⟨h1, h2⟩ := length_frames b
  have h3 := length_packWords _ h1
  have h4 : (canWords canId [b]).length = 3 := by rw [canWords, List.length_cons, h3]
  simp only [get_getD, canCols_at]
  refine ⟨List.take_left' h4, fun i hi => ?_, fun i hi => ?_⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), canWords, List.getElem?_cons_succ, ← List.getD_eq_getElem?_getD]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), h4, Nat.add_sub_cancel, ← List.getD_eq_getElem?_getD]

/-! ## The theorems -/

-- the runs are known from the check
attribute [local irreducible] Lanes.World.run canStart

/-- The two runs that `canCheck` does: the levels from outside on a quiet bus, and those with the
node on it, each with the word that the machine has to push. -/
def canOutside (lead cycles : Nat) : List ((Nat → List Nat → List (Nat × Nat)) × Word) :=
  [(fun u _ => [(cycles, Lanes.rep u (BitVec.allOnes 20))], 1),
    (fun u Ws => onRx u (lineOver lead cycles u (Ws.getD 3 0) (Ws.getD 4 0)), 0)]

/-- `canCheck` for all 256 payload bytes at once, on a quiet bus and with the levels that the node
leaves on CAN_RX. A run has `cycles` cycles, and the first `lead` come before the SOF. -/
def canRuns (lead cycles : Nat) (F : ChipState) (start : Nat → List Nat → Lanes.Chip × Lanes.Hosts) : Bool :=
  canCheck 256 F start canCols (canOutside lead cycles) (fun u Ws => lineOver lead cycles u (Ws.getD 1 0) (Ws.getD 2 0))

section Runs

variable {lead cycles : Nat} (hc : lead + canBitCycles * 64 ≤ cycles) {F : ChipState} {start : Nat → List Nat → Lanes.Chip × Lanes.Hosts}
  (h : canRuns lead cycles F start = true) (b : BitVec 8) {st : ChipState} {host : Lanes.Host}
  (hst : (start (Lanes.ones 256) canCols).1.at F b.toNat = st) (hh : (start (Lanes.ones 256) canCols).2.at b.toNat = host)
include hc h hst hh

/-- What `canRuns` says about a quiet bus: CAN_TX sends the frame, and the machine pushes a 1,
because nobody acknowledges. -/
theorem quiet_of_runs : ((Lanes.World.mk st canQuietEnv host).run cycles).1.map (fun x => Lanes.pinOf canTxPin x.1) =
      Lanes.expand (lineOf lead cycles (canFrame canId [b])) ∧
    (((Lanes.World.mk st canQuietEnv host).run cycles).2.st.sm 0).rx.data = [1] := by
  obtain ⟨-, ht, -⟩ := canCols_get b
  have hs : Lanes.Fits [(0, BitVec.allOnes 20)] b.toNat 0 [(cycles, Lanes.rep (Lanes.ones 256) (BitVec.allOnes 20))] :=
    ⟨fun j _ => by rw [Lanes.get_rep (by decide) b.isLt]; simp [Lanes.extAt], trivial⟩
  obtain ⟨h1, h2⟩ := canCheck_sound b.isLt h (.head _) hst hh hs
  rw [show Lanes.cycles [(cycles, Lanes.rep (Lanes.ones 256) (BitVec.allOnes 20))] = cycles from Nat.add_zero _] at h1 h2
  rw [lineOver_at b.isLt, ht 0 (by decide), ht 1 (by decide), expand_packWords hc _ (length_frames b).1] at h1
  exact ⟨h1, h2⟩

/-- What `canRuns` says about a node that has counted `ak` frames: CAN_TX sends the frame, the
machine pushes a 0, the acknowledge, and the node has counted one frame more. -/
theorem node_of_runs {m : CanNode} (ht : m.tx = canTxPin) (hr : m.rx = canRxPin) {ak : Nat} (hm : headSeen m lead ak = true) :
    ((Lanes.World.mk st (.canNode m) host).run cycles).1.map (fun x => Lanes.pinOf canTxPin x.1) =
        Lanes.expand (lineOf lead cycles (canFrame canId [b])) ∧
      (((Lanes.World.mk st (.canNode m) host).run cycles).2.st.sm 0).rx.data = [0] ∧
      (nodeOf ((Lanes.World.mk st (.canNode m) host).run cycles).2.env).map (·.acks) = some (ak + 1) := by
  obtain ⟨-, hf', hr'⟩ := canCols_get b
  obtain ⟨hf, hk⟩ := length_frames b
  have hE : Lanes.expand (Lanes.mapRuns (Lanes.get 20 · b.toNat)
      (onRx (Lanes.ones 256) (lineOver lead cycles (Lanes.ones 256) (canCols.getD 3 0) (canCols.getD 4 0)))) =
      (Lanes.expand (lineOf lead cycles (canAcked canId [b]))).map rxLevel := by
    rw [onRx_at b.isLt, lineOver_at b.isLt, ← Lanes.map_expand, hr' 0 (by decide), hr' 1 (by decide), expand_packWords hc _ hk]
  have hl : (Lanes.expand (lineOf lead cycles (canAcked canId [b]))).length = cycles := by
    have := congrArg List.length hE
    rw [Lanes.length_expand, List.length_map, cycles_mapRuns, cycles_onRx b.isLt hc] at this
    exact this.symm
  obtain ⟨s, hs⟩ : ∃ s, s = everyCycle
      (fun c => rxLevel ((Lanes.expand (lineOf lead cycles (canAcked canId [b]))).getD c true)) cycles := ⟨_, rfl⟩
  have hx : ∀ c < cycles, Lanes.extAt s c = rxLevel ((Lanes.expand (lineOf lead cycles (canAcked canId [b]))).getD c true) := by
    intro c hc; rw [hs, extAt_everyCycle _ _ _ hc]
  have hfit : Lanes.Fits s b.toNat 0
      (onRx (Lanes.ones 256) (lineOver lead cycles (Lanes.ones 256) (canCols.getD 3 0) (canCols.getD 4 0))) := by
    refine fits_of_expand s _ _ 0 fun j hj => ?_
    rw [cycles_onRx b.isLt hc] at hj
    rw [hE, Nat.zero_add, hx j hj, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by omega)]
    rfl
  obtain ⟨h1, h2⟩ := canCheck_sound b.isLt h (.tail _ (.head _)) hst hh hfit
  rw [cycles_onRx b.isLt hc] at h1 h2
  rw [lineOver_at b.isLt, hf' 0 (by decide), hf' 1 (by decide), expand_packWords hc _ hf] at h1
  obtain ⟨m', hm', hn⟩ := nodeRun_frame hm cycles b
  have h3 := run_node st host s m ht hr cycles _ h1 (fun c hc => by rw [hn]; exact hx c hc)
  rw [hn] at h3
  rw [h3]
  exact ⟨h1, h2, congrArg some hm'⟩

end Runs

/-- The one evaluation that the theorems need: the transmitter is switched on, and the host feeds it
the three words. -/
theorem canRuns_fed : canRuns canLead canCycles canStart (fun u Ws => (Lanes.Chip.of u canStart, .feed 0 (Ws.take 3))) = true := by
  decide +kernel

/-- In lane `b`, the evaluation starts with the chip and the host of `canRun`. -/
theorem canFed_at (b : BitVec 8) : (Lanes.Chip.of (Lanes.ones 256) canStart).at canStart b.toNat = canStart ∧
    (Lanes.Hosts.feed 0 (canCols.take 3)).at b.toNat = .feed 0 (canWords canId [b]) := by
  refine ⟨Lanes.Chip.at_of b.isLt canStart (by decide +kernel), ?_⟩
  rw [Lanes.Hosts.at, List.map_take, (canCols_get b).1]

/-- On a quiet bus CAN_TX sends the frame, and the machine pushes a 1, because nobody acknowledges. -/
theorem can_quiet (b : BitVec 8) :
    canTrace b = canExpected b ∧ ((canRun canQuietEnv b).2.1.sm canTxSm).rx.data = [1] := by
  obtain ⟨h1, h2⟩ := quiet_of_runs (by decide) canRuns_fed b (canFed_at b).1 (canFed_at b).2
  have e : canRun canQuietEnv b = _ := Lanes.runFeed_eq canStart 0 (canWords canId [b]) canQuietEnv canCycles
  refine ⟨?_, by rw [e]; exact h2⟩
  rw [canTrace, e, pinTrace, List.map_map]
  exact h1.trans (expand_lineOf _ _ _)

/-- **CAN_TX carries the encoder's stuffed frame, bit for bit at the bit period, for every data
byte.** -/
theorem can_tx_frame : ∀ b : BitVec 8, canTrace b = canExpected b := fun b => (can_quiet b).1

/-- A list is sent with each element for `n` cycles, and then comes `d`. In cycle `p` of period `k`
you see element `k`. -/
theorem getD_periods {α : Type _} (n p m : Nat) (hp : p < n) (d : α) : ∀ (l : List α) (k : Nat),
    (l.flatMap (List.replicate n) ++ List.replicate m d).getD (k * n + p) d = l.getD k d
  | [], k => by simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  | x :: l, 0 => by simp [List.getD_eq_getElem?_getD, List.getElem?_append, hp]
  | x :: l, k + 1 => by
      rw [List.flatMap_cons, List.append_assoc, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simp [Nat.succ_mul]; omega), List.length_replicate,
        show (k + 1) * n + p - n = k * n + p by rw [Nat.succ_mul]; omega, ← List.getD_eq_getElem?_getD,
        getD_periods n p m hp d l k]
      rfl

/-- The samples of the expected levels are the bits of the frame, and ones after its end. -/
theorem canSamples_expected (b : BitVec 8) (h : (canFrame canId [b]).length ≤ 67) :
    canSamples (canExpected b) = (List.range 67).map fun k => (canFrame canId [b]).getD k true := by
  have hl : (canExpected b).length = canCycles := by
    have e : canExpected b = Lanes.expand (lineOf canLead canCycles (canFrame canId [b])) := (expand_lineOf _ _ _).symm
    rw [e, Lanes.length_expand, cycles_lineOf _ (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _) (by decide))]
  rw [canSamples, hl]
  refine List.map_congr_left fun k _ => ?_
  rw [canExpected, List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega),
    List.length_replicate, show canLead + k * canBitCycles + canSamplePoint - canLead = k * canBitCycles + canSamplePoint by omega,
    ← List.getD_eq_getElem?_getD]
  exact getD_periods canBitCycles canSamplePoint _ (by decide) true _ k

/-- Reading a list past its end, with `d` as the default, gives the list and then `d` again and
again. -/
theorem map_getD_range {α : Type _} (l : List α) (n : Nat) (h : l.length ≤ n) (d : α) :
    (List.range n).map (fun k => l.getD k d) = l ++ List.replicate (n - l.length) d := by
  refine List.ext_getElem (by simp; omega) fun k h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, List.getElem_append, List.getElem_replicate]
  split <;> simp_all

/-- **The receiver model gets the identifier and the byte back from the levels on CAN_TX.** -/
theorem can_rx_decodes : ∀ b : BitVec 8, canReceive (canSamples (canTrace b)) = some (canId, [b]) := by
  intro b
  have h : (canFrame canId [b]).length ≤ 67 := Nat.le_trans (length_canFrame canId [b]) (by simp)
  rw [can_tx_frame, canSamples_expected b h, map_getD_range _ _ h]
  exact canReceive_canFrame canId [b] (by simp) _

/-- With a node on the bus the acknowledge bit is sampled dominant: one word in the RX FIFO, 0, and
one frame counted by the node. -/
theorem can_ack_seen : ∀ b : BitVec 8, canAckRun b = ([0], 1) := by
  intro b
  obtain ⟨-, h2, h3⟩ := node_of_runs (by decide) canRuns_fed b (canFed_at b).1 (canFed_at b).2 (m := canNodeStart) (ak := 0) rfl rfl
    (by decide +kernel)
  have e : canRun canNodeEnv b = _ := Lanes.runFeed_eq canStart 0 (canWords canId [b]) (.canNode canNodeStart) canCycles
  rw [canAckRun, e]
  exact Prod.ext h2 (congrArg (·.getD 0) h3)

/-- With nobody else on the bus the acknowledge bit is sampled recessive: one word in the RX FIFO,
1. -/
theorem can_no_ack : ∀ b : BitVec 8, ((canRun canQuietEnv b).2.1.sm canTxSm).rx.data = [1] := fun b => (can_quiet b).2

/-- The receiver model gets every identifier back from its frame, here with the data byte 0x55. -/
theorem can_codec_ids : ∀ id : BitVec 11, canReceive (canFrame id [0x55]) = some (id, [0x55]) := by
  intro id
  simpa using canReceive_canFrame id [0x55] (by decide) []

end Corollary.Proofs
