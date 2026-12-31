import Corollary.ISA

/-!
# Decoding all 65,536 instruction words

The instruction set leaves nothing over: each of the 65,536 words decodes to an instruction, and no
two words mean the same one. `encode_decode` says that if you decode a word and encode it again you
get the word back, and `decode_encode` says the same for instructions.

Lean's kernel checks both by trying everything (`decide +kernel`). For the first one there is a
theorem for each of the eight opcodes, so that each check goes over 8,192 words and needs 3.5 GB of
memory. One check of all words would need 16 GB. The second goes over every form of instruction and
every value of its fields. Neither uses an axiom other than `propext` and `Quot.sound`.
-/

namespace Corollary

/-- A 16-bit word is its opcode, its delay and side-set field, and its low byte, one after the
other. -/
theorem word_split (w : BitVec 16) :
    (w.extractLsb' 13 3 ++ w.extractLsb' 8 5) ++ w.extractLsb' 0 8 = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 8
  · simp [h]
  · by_cases h' : i - 8 < 5
    · have h1 : 8 + (i - 8) = i := by omega
      simp [h, h', h1]
    · have h1 : i - 8 - 5 < 3 := by omega
      have h2 : 13 + (i - 8 - 5) = i := by omega
      simp [h, h', h1, h2]

set_option maxHeartbeats 0 in
/-- If you decode a word with opcode 0, `jmp`, and encode it again, you get the same word. -/
theorem encode_decode_jmp : ∀ (ds : BitVec 5) (lo : BitVec 8),
    encode (decode ((0#3 ++ ds) ++ lo)) = (0#3 ++ ds) ++ lo := by decide +kernel

set_option maxHeartbeats 0 in
/-- If you decode a word with opcode 1, `wait`, and encode it again, you get the same word. -/
theorem encode_decode_wait : ∀ (ds : BitVec 5) (lo : BitVec 8),
    encode (decode ((1#3 ++ ds) ++ lo)) = (1#3 ++ ds) ++ lo := by decide +kernel

set_option maxHeartbeats 0 in
/-- If you decode a word with opcode 2, `in`, and encode it again, you get the same word. -/
theorem encode_decode_in : ∀ (ds : BitVec 5) (lo : BitVec 8),
    encode (decode ((2#3 ++ ds) ++ lo)) = (2#3 ++ ds) ++ lo := by decide +kernel

set_option maxHeartbeats 0 in
/-- If you decode a word with opcode 3, `out`, and encode it again, you get the same word. -/
theorem encode_decode_out : ∀ (ds : BitVec 5) (lo : BitVec 8),
    encode (decode ((3#3 ++ ds) ++ lo)) = (3#3 ++ ds) ++ lo := by decide +kernel

set_option maxHeartbeats 0 in
/-- If you decode a word with opcode 4, `push` or `pull`, and encode it again, you get the same
word. -/
theorem encode_decode_push_pull : ∀ (ds : BitVec 5) (lo : BitVec 8),
    encode (decode ((4#3 ++ ds) ++ lo)) = (4#3 ++ ds) ++ lo := by decide +kernel

set_option maxHeartbeats 0 in
/-- If you decode a word with opcode 5, `mov`, and encode it again, you get the same word. -/
theorem encode_decode_mov : ∀ (ds : BitVec 5) (lo : BitVec 8),
    encode (decode ((5#3 ++ ds) ++ lo)) = (5#3 ++ ds) ++ lo := by decide +kernel

set_option maxHeartbeats 0 in
/-- If you decode a word with opcode 6, `irq`, and encode it again, you get the same word. -/
theorem encode_decode_irq : ∀ (ds : BitVec 5) (lo : BitVec 8),
    encode (decode ((6#3 ++ ds) ++ lo)) = (6#3 ++ ds) ++ lo := by decide +kernel

set_option maxHeartbeats 0 in
/-- If you decode a word with opcode 7, `set`, and encode it again, you get the same word. -/
theorem encode_decode_set : ∀ (ds : BitVec 5) (lo : BitVec 8),
    encode (decode ((7#3 ++ ds) ++ lo)) = (7#3 ++ ds) ++ lo := by decide +kernel

/-- **Decode any word and encode it again: you get the word back.** -/
theorem encode_decode (w : BitVec 16) : encode (decode w) = w := by
  rw [← word_split w]
  generalize w.extractLsb' 13 3 = opc
  generalize w.extractLsb' 8 5 = ds
  generalize w.extractLsb' 0 8 = lo
  have h : opc = 0#3 ∨ opc = 1#3 ∨ opc = 2#3 ∨ opc = 3#3 ∨ opc = 4#3 ∨ opc = 5#3 ∨
      opc = 6#3 ∨ opc = 7#3 := by
    revert opc; decide
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact encode_decode_jmp ds lo
  · exact encode_decode_wait ds lo
  · exact encode_decode_in ds lo
  · exact encode_decode_out ds lo
  · exact encode_decode_push_pull ds lo
  · exact encode_decode_mov ds lo
  · exact encode_decode_irq ds lo
  · exact encode_decode_set ds lo

set_option maxHeartbeats 0 in
/-- **Encode any instruction and decode it again: you get the instruction back.** -/
theorem decode_encode (i : Instr) : decode (encode i) = i := by
  obtain ⟨ds, op⟩ := i
  cases op with
  | jmp c a => revert ds a; cases c <;> decide +kernel
  | wait pol src idx => revert ds idx; cases pol <;> cases src <;> decide +kernel
  | in_ s n => revert ds n; cases s <;> decide +kernel
  | out d n => revert ds n; cases d <;> decide +kernel
  | push f b low => revert ds low; cases f <;> cases b <;> decide +kernel
  | pull e b low => revert ds low; cases e <;> cases b <;> decide +kernel
  | mov d o s => revert ds; cases d <;> cases o <;> cases s <;> decide +kernel
  | irq h c w idx => revert ds idx; cases h <;> cases c <;> cases w <;> decide +kernel
  | set d data => revert ds data; cases d <;> decide +kernel

/-- Two different instructions never have the same word. -/
theorem encode_injective {a b : Instr} (h : encode a = encode b) : a = b := by
  have := congrArg decode h
  simpa [decode_encode] using this

/-- Two different words never mean the same instruction. -/
theorem decode_injective {a b : BitVec 16} (h : decode a = decode b) : a = b := by
  have := congrArg encode h
  simpa [encode_decode] using this

end Corollary
