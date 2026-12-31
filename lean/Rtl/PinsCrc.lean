import Rtl.ChipP
import Corollary.Programs.Crc

/-!
# CRC pin behavior

A theorem about the Verilog with the image `crc_stream` as `corollary emit` writes it, at divider 1
on machine 0. After a reset the host loads the image over the SPI port, writes the initial value of
CRC-32 to the CRC register of the machine, switches the machine on, sends the bytes, one word each,
leaves the port alone for any number of clocks, and reads the CRC register. The theorem says what it
sees on MISO in that read.

It holds for every list of bytes, of any length, and for every environment, since the program reads
no pin. The proof is by induction on the bytes, not by evaluation. Between two bytes the machine
waits with the CRC of the bytes so far in its register, and eight clocks after a word has arrived it
waits again.
-/

namespace Rtl.Chip
open Corollary Corollary.Proofs Corollary.Programs

-- a session is thousands of clocks, and neither the elaborator nor the kernel must try to run one with
-- a variable for a byte in it
attribute [local irreducible] ChipState.step ChipState.hostWrite
set_option maxRecDepth 100000

/-- The writes of a host that computes the CRC-32 of the bytes `bs`. It loads the image, sets the
CRC register to its initial value, switches the machine on and sends a word for each byte. -/
def crcW (bs : List (BitVec 8)) : List (BitVec 7 × Word) :=
  sessionW (loadW crcSm (crcStream crc32) ++ [(Reg.smCrc crcSm, crc32.init)]) crcSm [] (1 <<< crcSm)
    (txW crcSm (bs.map (crcByteWord crc32)))

/-! ## The machine -/

/-- The settings of the image `crcStream crc32`. -/
def crcCfg : SMConfig := (crcStream crc32).config

/-- The program memory with the image `crcStream crc32`. -/
def crcMem : Array (BitVec 16) := (loaded crcSm (crcStream crc32)).imem

/-- The CRC register after the first `j` bits of `w`, the least significant one first, if it was `c`
before. -/
def crcBits (c w : Word) : Nat → Word
  | 0 => c
  | j + 1 => crcStep true crc32.poly (crcBits c w j) (w.getLsbD j)

/-- The machine with `tx` in its FIFO, `k` bits of `o` shifted out and `c` in the CRC register. -/
def crcSt (tx : List Word) (o : Word) (k : Nat) (c : Word) (a b : Bool) : SMState :=
  { osr := o, osrCnt := k, crc := c, tx := ⟨tx⟩, stalled := a, txStall := b }

/-- The program is one instruction, `out null, 1`. -/
theorem crc_word (q : UartTx.St) : (q.env crcCfg crcMem).imem 0#5 = 0x6061#16 := by
  show crcMem.getD 0 0 = 0x6061#16
  decide +kernel

/-- One execution cycle of the machine: it shifts one bit through the CRC register, or waits for a
word. -/
theorem crc_tick (e : SMEnv) (he : e.imem 0#5 = 0x6061#16) (sh : Shared) (c w o : Word) (a b : Bool) :
    (∀ k, 8 ≤ k → SM.tick crcCfg 0 e sh (crcSt [] o k c a b) = (crcSt [] o k c true true, sh)) ∧
      (∀ k, 8 ≤ k → SM.tick crcCfg 0 e sh (crcSt [w] o k c a b) = (crcSt [] (w >>> 1) 1 (crcBits c w 1) false b, sh)) ∧
      ∀ j, j < 8 → SM.tick crcCfg 0 e sh (crcSt [] (w >>> j) j (crcBits c w j) a b) =
        (crcSt [] (w >>> (j + 1)) (j + 1) (crcBits c w (j + 1)) false b, sh) := by
  have hd : decode 0x6061#16 = { op := .out .null 1#5, ds := 0#5 } := by decide
  have h1 : crcCfg.shift.autopull = true := by decide
  have h2 : thresh crcCfg.shift.pullThresh = 8 := by decide
  have h3 : splitDs crcCfg 0#5 = { sideEnable := false, sideData := 0#5, delay := 0 } := rfl
  have h4 : crcCfg.exec.wrapTop = 0#5 ∧ crcCfg.exec.wrapBottom = 0#5 := by decide
  have h5 : crcCfg.shift.outShiftRight = true := by decide
  have h6 : crcCfg.shift.crcOut = true ∧ crcCfg.shift.crcRight = true ∧ crcCfg.crcPoly = crc32.poly := by decide
  have h7 : (lowMask 1)[0] = true := by decide
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun j hj => ?_⟩
  · simp [SM.tick, crcSt, SMState.currentWord, he, hd, autopullRefill, Fifo.isEmpty, execOp, execOut, h1, h2, h3, hk, applySideSet]
  · simp [SM.tick, crcSt, SMState.currentWord, he, hd, autopullRefill, Fifo.isEmpty, Fifo.peek, Fifo.drop, execOp, execOut, h1, h2, h3, h4, h5,
      h6, h7, hk, applySideSet, bitCount, shiftOut, crcFeed, crcBits]
  · have hk : ¬ 8 ≤ j := by omega
    have hm : min 32 (j + 1) = j + 1 := by omega
    simp [SM.tick, crcSt, SMState.currentWord, he, hd, autopullRefill, Fifo.isEmpty, execOp, execOut, h1, h2, h3, h4, h5, h6, h7, hk, hm,
      applySideSet, bitCount, shiftOut, crcFeed, crcBits, BitVec.shiftRight_add]

/-! ## The chip -/

/-- The chip with the image loaded, machine 0 on and in a state that satisfies `P`. -/
def CrcChip (P : SMState → Prop) (st : ChipState) : Prop := ∃ q : UartTx.St, P q.s ∧ st = q.chip crcCfg crcMem

/-- The machine between two bytes. -/
def Waits (c : Word) (s : SMState) : Prop := ∃ o k a b, 8 ≤ k ∧ s = crcSt [] o k c a b

/-- The machine with the word `w` in its FIFO. -/
def Has (w c : Word) (s : SMState) : Prop := ∃ o k a b, 8 ≤ k ∧ s = crcSt [w] o k c a b

/-- The machine after `j` bits of `w`. -/
def Shifts (w c : Word) (j : Nat) (s : SMState) : Prop := ∃ a b, s = crcSt [] (w >>> j) j (crcBits c w j) a b

/-- After eight bits the machine waits again. -/
theorem Shifts.waits {w c : Word} {s : SMState} (h : Shifts w c 8 s) : Waits (crcBits c w 8) s := by
  obtain ⟨a, b, h⟩ := h; exact ⟨_, 8, a, b, Nat.le_refl 8, h⟩

/-- In an execution cycle the registers of the machine become what `SM.tick` makes of them. -/
theorem crc_exec {q : UartTx.St} {tx tx' : List Word} {o o' : Word} {k k' : Nat} {c c' : Word} {a b a' b' : Bool} (hq : q.s = crcSt tx o k c a b)
    (h : SM.tick crcCfg 0 (q.env crcCfg crcMem) q.sh (crcSt tx o k c a b) = (crcSt tx' o' k' c' a' b', q.sh)) :
    (q.exec crcCfg crcMem).s = crcSt tx' o' k' c' a' b' := by
  have ht : q.ticks = true := by unfold UartTx.St.ticks; rw [hq]; rfl
  have hd : crcCfg.div = 1 := by decide
  unfold UartTx.St.exec
  rw [ht, hq, h, hd]
  rfl

/-- A machine that waits keeps waiting. -/
theorem exec_waits {q : UartTx.St} {c : Word} (h : Waits c q.s) : Waits c (q.exec crcCfg crcMem).s := by
  obtain ⟨o, k, a, b, hk, hq⟩ := h
  exact ⟨o, k, true, true, hk, crc_exec hq ((crc_tick _ (crc_word q) q.sh c 0 o a b).1 k hk)⟩

/-- A machine with a word shifts its first bit. -/
theorem exec_has {q : UartTx.St} {w c : Word} (h : Has w c q.s) : Shifts w c 1 (q.exec crcCfg crcMem).s := by
  obtain ⟨o, k, a, b, hk, hq⟩ := h
  exact ⟨false, b, crc_exec hq ((crc_tick _ (crc_word q) q.sh c w o a b).2.1 k hk)⟩

/-- A machine that has shifted `j` bits of its word, fewer than eight, shifts the next one. -/
theorem exec_shifts {q : UartTx.St} {w c : Word} {j : Nat} (hj : j < 8) (h : Shifts w c j q.s) : Shifts w c (j + 1) (q.exec crcCfg crcMem).s := by
  obtain ⟨a, b, hq⟩ := h
  exact ⟨false, b, crc_exec hq ((crc_tick _ (crc_word q) q.sh c w 0 a b).2.2 j hj)⟩

/-- A clock in which the host doesn't write. If an execution cycle leads from every state with `P`
to one with `Q`, the clock leads the chip from `P` to `Q`. -/
theorem crc_step {P Q : SMState → Prop} (h : ∀ q : UartTx.St, P q.s → Q (q.exec crcCfg crcMem).s) {st : ChipState} (hs : CrcChip P st)
    (pads : BitVec 20) : CrcChip Q (st.step pads none).1 := by
  obtain ⟨q, hq, rfl⟩ := hs
  exact ⟨{ q.exec crcCfg crcMem with sync1 := pads, sync2 := q.sync1 }, h q hq, by rw [UartTx.step_none, UartTx.machines_chip]; rfl⟩

/-- If the host writes a word while the machine waits for one, the word is in the FIFO after this
clock, and the CRC register has kept its value. -/
theorem crc_push {c : Word} {st : ChipState} (hs : CrcChip (Waits c) st) (w : Word) (pads : BitVec 20) :
    CrcChip (Has w c) (st.step pads (some (.write (Reg.txf crcSm) w))).1 := by
  obtain ⟨q, hq, rfl⟩ := hs
  obtain ⟨o, k, a, b, hk, he⟩ := exec_waits hq
  refine ⟨{ (q.exec crcCfg crcMem).push w with sync1 := pads, sync2 := q.sync1 }, ⟨o, k, a, b, hk, ?_⟩, ?_⟩
  · show ((q.exec crcCfg crcMem).push w).s = _
    unfold UartTx.St.push
    rw [he]; rfl
  · rw [UartTx.step_write, UartTx.machines_chip, show Reg.txf crcSm = Reg.txf uartTxSm from rfl, UartTx.hostWrite_chip]; rfl

/-- Without a word the machine waits for any number of clocks. -/
theorem waits_run {c : Word} : ∀ (n k : Nat) (st : ChipState) (env : Env), CrcChip (Waits c) st →
    CrcChip (Waits c) (runL (List.replicate n none) k st env).2.1
  | 0, _, _, _, h => h
  | n + 1, k, _, _, h => waits_run n (k + 1) _ _ (crc_step (fun _ => exec_waits) h _)

/-- In the middle of a byte, the machine finishes it and waits. -/
theorem shifts_run {w c : Word} : ∀ (i j n k : Nat) (st : ChipState) (env : Env), i + j = 8 → i ≤ n → CrcChip (Shifts w c j) st →
    CrcChip (Waits (crcBits c w 8)) (runL (List.replicate n none) k st env).2.1
  | 0, j, n, k, st, env, hi, _, ⟨q, hq, e⟩ => waits_run n k st env ⟨q, Shifts.waits (by rwa [show j = 8 by omega] at hq), e⟩
  | i + 1, j, n + 1, k, _, env, hi, hn, h =>
      shifts_run i (j + 1) n (k + 1) _ _ (by omega) (by omega) (crc_step (fun _ => exec_shifts (by omega)) h _)

/-- From eight clocks after this one on, the machine waits with `c` in the CRC register. -/
def Settled (c : Word) (st : ChipState) : Prop := ∀ (n k : Nat) (env : Env), 8 ≤ n → CrcChip (Waits c) (runL (List.replicate n none) k st env).2.1

/-- The SPI frame that brings one more word `w`: eight clocks after it at the latest, the low eight
bits of `w` have gone through the CRC register and the machine waits again. -/
theorem settled_frame {c : Word} {st : ChipState} (h : Settled c st) (w : Word) (k : Nat) (env : Env) :
    Settled (crcBits c w 8) (runL (sessionOps [(Reg.txf crcSm, w)]) k st env).2.1 := by
  intro n k' env' hn
  have e : sessionOps [(Reg.txf crcSm, w)] = List.replicate 322 none ++ (some (.write (Reg.txf crcSm) w) :: List.replicate 3 none) := by
    simp only [sessionOps, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]; rfl
  rw [e, runL_append]
  dsimp only
  have h1 := h 322 k env (by omega)
  generalize (runL (List.replicate 322 none) k st env).2.1 = s1 at *
  generalize (runL (List.replicate 322 none) k st env).2.2 = e1 at *
  rw [runL_cons]
  have h2 := crc_push h1 w (e1.pads (k + (List.replicate 322 (none : Option HostOp)).length) s1.outputs).1
  exact shifts_run 5 3 n k' _ env' rfl (by omega)
    (crc_step (fun _ => exec_shifts (by decide)) (crc_step (fun _ => exec_shifts (by decide)) (crc_step (fun _ => exec_has) h2 _) _) _)

/-- After the SPI frames of the words `ws`, eight clocks later at the latest, the low eight bits of
every word have gone through the CRC register, one word after the other, and the machine waits
again. -/
theorem settled_words : ∀ (ws : List Word) {c : Word} {st : ChipState} (k : Nat) (env : Env), Settled c st →
    Settled (ws.foldl (crcBits · · 8) c) (runL (sessionOps (txW crcSm ws)) k st env).2.1
  | [], _, _, _, _, h => h
  | w :: ws, _, st, k, env, h => by
      have e : sessionOps (txW crcSm (w :: ws)) = sessionOps [(Reg.txf crcSm, w)] ++ sessionOps (txW crcSm ws) := by
        simp only [sessionOps, txW, List.map_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [e, runL_append]
      exact settled_words ws _ _ (settled_frame h w k env)

/-! ## The bytes -/

/-- Eight bits of a word are the bits of its byte. -/
theorem crcBits_byte (c : Word) (b : BitVec 8) : crcBits c (crcByteWord crc32 b) 8 = (lsbBits b).foldl (crcStep true crc32.poly) c := by
  have h : ∀ j, j < 8 → (crcByteWord crc32 b).getLsbD j = b.getLsbD j := by
    intro j hj
    show (b.setWidth 32).getLsbD j = _
    simp only [BitVec.getLsbD_setWidth, show decide (j < 32) = true by simp; omega, Bool.true_and]
  simp only [crcBits, h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide),
    h 7 (by decide)]
  rfl

/-- For a list of bytes, eight bits of each word are the bits of its byte. -/
theorem crcBits_bytes : ∀ (bs : List (BitVec 8)) (c : Word), (bs.map (crcByteWord crc32)).foldl (crcBits · · 8) c =
    (bs.flatMap lsbBits).foldl (crcStep true crc32.poly) c
  | [], _ => rfl
  | b :: bs, c => by
      rw [List.map_cons, List.foldl_cons, List.flatMap_cons, List.foldl_append, ← crcBits_byte, crcBits_bytes bs]

/-! ## The session -/

/-- The chip after the load, with the machine off and the initial value in the CRC register. -/
def crcLoaded : ChipState := (loaded crcSm (crcStream crc32)).hostWrite (Reg.smCrc crcSm) crc32.init

/-- The host's writes lead to the chip `crcLoaded`. -/
theorem crc_boots : Boots (loadW crcSm (crcStream crc32) ++ [(Reg.smCrc crcSm, crc32.init)]) crcLoaded :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- Switched on, the machine waits with the initial value. -/
theorem crc_ready (p q : BitVec 20) : CrcChip (Waits crc32.init) (withSync p q (ready crcLoaded crcSm [] (1 <<< crcSm))) := by
  have h : withSync 0 0 (ready crcLoaded crcSm [] (1 <<< crcSm)) =
      (UartTx.St.mk (crcSt [] 0 32 crc32.init false false) crcLoaded.shared 0 0).chip crcCfg crcMem := by decide +kernel
  exact ⟨⟨crcSt [] 0 32 crc32.init false false, crcLoaded.shared, p, q⟩, ⟨0, 32, false, false, by decide, rfl⟩,
    congrArg (withSync p q) h⟩

/-- Eight clocks after the session of `crcW` at the latest, all bits of the bytes `bs` have gone
through the CRC register, which began with the initial value of CRC-32, and the machine waits for
more. -/
theorem crc_session (bs : List (BitVec 8)) (env : Env) :
    Settled ((bs.flatMap lsbBits).foldl (crcStep true crc32.poly) crc32.init) (runL (sessionOps (crcW bs)) 0 {} env).2.1 := by
  obtain ⟨p, q, env', he⟩ : ∃ p q env', beside (bootOuts (bootRuns (loadW crcSm (crcStream crc32) ++ [(Reg.smCrc crcSm, crc32.init)]))
      ([] : List Word).length crcLoaded.outputs) 0 (0, 0, env) = (p, q, env') := by
    generalize beside _ _ _ = x
    exact ⟨x.1, x.2.1, x.2.2, rfl⟩
  have h := onModel_run crc_boots.eq crc_boots.rest (0 : Fin 3) [] (1 <<< crcSm) (txW crcSm (bs.map (crcByteWord crc32))) 0 he
  dsimp only at h
  unfold onModel at h
  rw [List.replicate_zero, List.append_nil, List.append_nil, runL_append] at h
  have h := congrArg (·.2.1) h
  dsimp only at h
  have e : runL (sessionOps (crcW bs)) 0 {} env = runL (sessionOps (sessionW (loadW crcSm (crcStream crc32) ++ [(Reg.smCrc crcSm, crc32.init)])
    ((0 : Fin 3) : Nat) [] (1 <<< crcSm) (txW crcSm (bs.map (crcByteWord crc32))))) 0 {} env := rfl
  rw [e, h, ← crcBits_bytes]
  exact settled_words _ _ _ fun n k env _ => waits_run n k _ env (waits_run 3 _ _ _ (crc_ready p q))

/-- A read of the CRC register returns what is in it. -/
theorem crc_read {c : Word} {st : ChipState} (h : CrcChip (Waits c) st) : (st.hostRead (Reg.smCrc crcSm)).1 = c := by
  obtain ⟨q, ⟨o, k, a, b, -, hq⟩, rfl⟩ := h
  show q.s.crc = c
  rw [hq]; rfl

/-- **The CRC-32 of any bytes, at the pins.** For every list `bs` of bytes, every number `n` of
clocks of rest and every behaviour `env` of the other input pins, the host that sends `bs` and then
reads the CRC register sees on MISO what `crcStep`, the bitwise definition of a CRC, makes of the
bits of `bs`, the least significant bit first, with the polynomial and the initial value of CRC-32. -/
theorem pins_crc_stream (bs : List (BitVec 8)) (n : Nat) (env : Env) :
    seesF (readBack (crcW bs) n (Reg.smCrc crcSm) 1) 0 resetF env =
      [onMiso ((bs.flatMap lsbBits).foldl (crcStep true crc32.poly) crc32.init)] := by
  have ne : Reg.smCrc crcSm ≠ Reg.gpioIn := by decide
  have h := crc_session bs env (n + 66) (0 + (sessionOps (crcW bs)).length) (runL (sessionOps (crcW bs)) 0 {} env).2.2 (by omega)
  rw [(session_run (readBack (crcW bs) n (Reg.smCrc crcSm) 1) (fun a ha => mem_readBack ha ▸ ne) env).2, reads_once]
  generalize (runL (List.replicate (n + 66) none) _ _ _).2.1 = st at *
  rw [List.map_cons, List.map_nil, crc_read h]

/-- The check string of the CRC catalogue, `123456789`: after the final xor the host has the
catalogue's check value. -/
theorem pins_crc_check (n : Nat) (env : Env) :
    ∃ reg, seesF (readBack (crcW checkString) n (Reg.smCrc crcSm) 1) 0 resetF env = [onMiso reg] ∧ crc32.result reg = 0xCBF43926 :=
  ⟨_, pins_crc_stream checkString n env, by decide +kernel⟩

end Rtl.Chip
