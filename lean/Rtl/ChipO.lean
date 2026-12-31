import Rtl.ChipI
set_option linter.all false
set_option maxRecDepth 10000

/-!
# Register readback

A host can read the settings, the machine’s states, the FIFOs and the pins. In the Verilog a
multiplexer picks the register, in the model `ChipState.hostRead` computes the word. `read_eq` says
that the two agree for every address but GPIO_IN. That one is left out because its bits for the
output pins depend on what the model takes as the level of those pads.
-/

namespace Rtl.Chip
open Corollary
open Rtl.Bridge
open Rtl.Spec (b ofBool)

/-- What the read multiplexer gets from one machine: its configuration registers and the outputs of
the machine. There are four such slots, and three of them have a machine. -/
structure Slot where
  clkdiv : BitVec 16
  exec : BitVec 21
  shift : BitVec 17
  pins : BitVec 32
  poly : BitVec 32
  stalled : BitVec 1
  osrCnt : BitVec 6
  isrCnt : BitVec 6
  pc : BitVec 5
  instr : BitVec 16
  crc : BitVec 32
  rxf : BitVec 32
  txEmpty : BitVec 1
  txFull : BitVec 1
  rxEmpty : BitVec 1
  rxFull : BitVec 1
  txLevel : BitVec 3
  rxLevel : BitVec 3
  fdebug : BitVec 4

/-- The eight registers of a slot as the host reads them, by their number `j`. -/
def Slot.read (s : Slot) (j : BitVec 3) : BitVec 32 :=
  if j = 0#3 then 0#16 ++ s.clkdiv else if j = 1#3 then s.stalled ++ 0#10 ++ s.exec else if j = 2#3 then 0#15 ++ s.shift
  else if j = 3#3 then 0#10 ++ s.osrCnt ++ 0#2 ++ s.isrCnt ++ 0#3 ++ s.pc else if j = 4#3 then 0#16 ++ s.instr
  else if j = 5#3 then s.pins else if j = 6#3 then s.poly else s.crc

/-- The slot of machine 0. -/
def slot0 (i : Top.In) (r : Top.Regs) : Slot :=
  ⟨r.cfg_clkdiv_0, r.cfg_execctrl_0, r.cfg_shiftctrl_0, r.cfg_pinctrl_0, r.cfg_crcpoly_0, i.sm_0_u_sm_stalled_o, i.sm_0_u_sm_osr_cnt_o,
    i.sm_0_u_sm_isr_cnt_o, i.sm_0_u_sm_pc_o, i.sm_0_u_sm_instr_o, i.sm_0_u_sm_crc_o, i.sm_0_u_sm_rxf_rdata, i.sm_0_u_sm_tx_empty,
    i.sm_0_u_sm_tx_full, i.sm_0_u_sm_rx_empty, i.sm_0_u_sm_rx_full, i.sm_0_u_sm_tx_level, i.sm_0_u_sm_rx_level, i.sm_0_u_sm_fdebug⟩
/-- The slot of machine 1. -/
def slot1 (i : Top.In) (r : Top.Regs) : Slot :=
  ⟨r.cfg_clkdiv_1, r.cfg_execctrl_1, r.cfg_shiftctrl_1, r.cfg_pinctrl_1, r.cfg_crcpoly_1, i.sm_1_u_sm_stalled_o, i.sm_1_u_sm_osr_cnt_o,
    i.sm_1_u_sm_isr_cnt_o, i.sm_1_u_sm_pc_o, i.sm_1_u_sm_instr_o, i.sm_1_u_sm_crc_o, i.sm_1_u_sm_rxf_rdata, i.sm_1_u_sm_tx_empty,
    i.sm_1_u_sm_tx_full, i.sm_1_u_sm_rx_empty, i.sm_1_u_sm_rx_full, i.sm_1_u_sm_tx_level, i.sm_1_u_sm_rx_level, i.sm_1_u_sm_fdebug⟩
/-- The slot of machine 2. -/
def slot2 (i : Top.In) (r : Top.Regs) : Slot :=
  ⟨r.cfg_clkdiv_2, r.cfg_execctrl_2, r.cfg_shiftctrl_2, r.cfg_pinctrl_2, r.cfg_crcpoly_2, i.sm_2_u_sm_stalled_o, i.sm_2_u_sm_osr_cnt_o,
    i.sm_2_u_sm_isr_cnt_o, i.sm_2_u_sm_pc_o, i.sm_2_u_sm_instr_o, i.sm_2_u_sm_crc_o, i.sm_2_u_sm_rxf_rdata, i.sm_2_u_sm_tx_empty,
    i.sm_2_u_sm_tx_full, i.sm_2_u_sm_rx_empty, i.sm_2_u_sm_rx_full, i.sm_2_u_sm_tx_level, i.sm_2_u_sm_rx_level, i.sm_2_u_sm_fdebug⟩
/-- The fourth slot. It has configuration registers but no machine. -/
def slot3 (r : Top.Regs) : Slot :=
  ⟨r.cfg_clkdiv_3, r.cfg_execctrl_3, r.cfg_shiftctrl_3, r.cfg_pinctrl_3, r.cfg_crcpoly_3, 0, 32, 0, 0, r.imem_0, 0, 0, 1, 0, 1, 0, 0, 0, 0⟩

/-- The read multiplexer: what the host reads at the address `a`. This is a register of the top
module, the first word of an RX FIFO or one of the eight registers of a slot, and 0 where there's no
register. -/
def readMux (a : BitVec 7) (r : Top.Regs) (s0 s1 s2 s3 : Slot) : BitVec 32 :=
  if a = 0x00#7 then 0#28 ++ r.sm_enable
  else if a = 0x01#7 then
    0#4 ++ (s3.txEmpty ++ s2.txEmpty ++ s1.txEmpty ++ s0.txEmpty) ++ 0#4 ++ (s3.txFull ++ s2.txFull ++ s1.txFull ++ s0.txFull) ++
      0#4 ++ (s3.rxEmpty ++ s2.rxEmpty ++ s1.rxEmpty ++ s0.rxEmpty) ++ 0#4 ++ (s3.rxFull ++ s2.rxFull ++ s1.rxFull ++ s0.rxFull)
  else if a = 0x02#7 then
    0#4 ++ (s3.fdebug.extractLsb' 3 1 ++ s2.fdebug.extractLsb' 3 1 ++ s1.fdebug.extractLsb' 3 1 ++ s0.fdebug.extractLsb' 3 1) ++
      0#4 ++ (s3.fdebug.extractLsb' 2 1 ++ s2.fdebug.extractLsb' 2 1 ++ s1.fdebug.extractLsb' 2 1 ++ s0.fdebug.extractLsb' 2 1) ++
      0#4 ++ (s3.fdebug.extractLsb' 1 1 ++ s2.fdebug.extractLsb' 1 1 ++ s1.fdebug.extractLsb' 1 1 ++ s0.fdebug.extractLsb' 1 1) ++
      0#4 ++ (s3.fdebug.extractLsb' 0 1 ++ s2.fdebug.extractLsb' 0 1 ++ s1.fdebug.extractLsb' 0 1 ++ s0.fdebug.extractLsb' 0 1)
  else if a = 0x03#7 then
    ((0#1 ++ s3.rxLevel) ++ (0#1 ++ s3.txLevel)) ++ ((0#1 ++ s2.rxLevel) ++ (0#1 ++ s2.txLevel)) ++
      ((0#1 ++ s1.rxLevel) ++ (0#1 ++ s1.txLevel)) ++ ((0#1 ++ s0.rxLevel) ++ (0#1 ++ s0.txLevel))
  else if a = 0x04#7 then 0#24 ++ r.ch_irq_0
  else if a = 0x06#7 then 0#12 ++ (r.sync2 ^^^ r.in_inv)
  else if a = 0x07#7 then 0#12 ++ r.pins_out
  else if a = 0x08#7 then 0#24 ++ r.pins_dir
  else if a = 0x09#7 then 0#24 ++ r.oe_inv
  else if a = 0x0A#7 then 0#17 ++ r.out_inv
  else if a = 0x0B#7 then 0x434F524F#32
  else if a = 0x0C#7 then 3#32
  else if a = 0x0D#7 then 0#12 ++ r.in_inv
  else if a = 0x14#7 then s0.rxf else if a = 0x15#7 then s1.rxf else if a = 0x16#7 then s2.rxf else if a = 0x17#7 then s3.rxf
  else if a.extractLsb' 5 2 = 1#2 then
    if a.extractLsb' 3 2 = 0#2 then s0.read (a.extractLsb' 0 3) else if a.extractLsb' 3 2 = 1#2 then s1.read (a.extractLsb' 0 3)
    else if a.extractLsb' 3 2 = 2#2 then s2.read (a.extractLsb' 0 3) else s3.read (a.extractLsb' 0 3)
  else 0#32

/-- The netlist's read multiplexer is `readMux`. -/
theorem rdata_eq (i : Top.In) (r : Top.Regs) :
    Top.out_u_spi_rdata i r = readMux i.u_spi_addr r (slot0 i r) (slot1 i r) (slot2 i r) (slot3 r) := by
  unfold readMux Slot.read slot0 slot1 slot2 slot3
  simp only [rtl_net]
  bv_decide

/-! ### The slots against the machines of the model -/

/-- EXECCTRL, unpacked into its fields and packed again, is the same word. -/
theorem exec_word (e : BitVec 21) : (ExecCtrl.ofWord (e.setWidth 32)).toWord = 0#11 ++ e := by
  have hb : ∀ (v : Word) (k : Nat), BitVec.ofBool (v.getLsbD k) = v.extractLsb' k 1 := fun v k => by ext j hj; simp [show j = 0 by omega]
  unfold ExecCtrl.toWord ExecCtrl.ofWord; simp only [hb]; bv_decide
/-- SHIFTCTRL, unpacked into its fields and packed again, is the same word. -/
theorem shift_word (s : BitVec 17) : (ShiftCtrl.ofWord (s.setWidth 32)).toWord = 0#15 ++ s := by
  have hb : ∀ (v : Word) (k : Nat), BitVec.ofBool (v.getLsbD k) = v.extractLsb' k 1 := fun v k => by ext j hj; simp [show j = 0 by omega]
  unfold ShiftCtrl.toWord ShiftCtrl.ofWord; simp only [hb]; bv_decide
/-- PINCTRL, unpacked into its fields and packed again, is the same word. -/
theorem pins_word (p : Word) : (PinCtrl.ofWord p).toWord = p := by
  unfold PinCtrl.toWord PinCtrl.ofWord; dsimp only; bv_decide

/-- The slot `s` shows the machine state `m`, the settings `cfg` and the program `im`. -/
structure Shows (s : Slot) (m : SMState) (cfg : SMConfig) (im : BitVec 5 → BitVec 16) : Prop where
  clkdiv : clkdivToWord cfg.clkdiv = 0#16 ++ s.clkdiv
  exec : cfg.exec.toWord ||| ((BitVec.ofBool m.stalled).setWidth 32 <<< 31) = s.stalled ++ 0#10 ++ s.exec
  shift : cfg.shift.toWord = 0#15 ++ s.shift
  pc : (m.pc.setWidth 32 ||| (BitVec.ofNat 32 m.isrCnt <<< 8) ||| (BitVec.ofNat 32 m.osrCnt <<< 16) : BitVec 32) =
    0#10 ++ s.osrCnt ++ 0#2 ++ s.isrCnt ++ 0#3 ++ s.pc
  instr : (m.currentWord { pinsIn := 0, imem := im }).setWidth 32 = 0#16 ++ s.instr
  pins : cfg.pins.toWord = s.pins
  poly : cfg.crcPoly = s.poly
  crc : m.crc = s.crc
  rxf : (if m.rx.isEmpty then 0 else m.rx.peek : Word) = s.rxf
  txEmpty : BitVec.ofBool m.tx.isEmpty = s.txEmpty
  txFull : BitVec.ofBool m.tx.isFull = s.txFull
  rxEmpty : BitVec.ofBool m.rx.isEmpty = s.rxEmpty
  rxFull : BitVec.ofBool m.rx.isFull = s.rxFull
  txLevel : BitVec.ofNat 4 m.tx.level = 0#1 ++ s.txLevel
  rxLevel : BitVec.ofNat 4 m.rx.level = 0#1 ++ s.rxLevel
  txStall : BitVec.ofBool m.txStall = s.fdebug.extractLsb' 3 1
  txOver : BitVec.ofBool m.txOver = s.fdebug.extractLsb' 2 1
  rxUnder : BitVec.ofBool m.rxUnder = s.fdebug.extractLsb' 1 1
  rxStall : BitVec.ofBool m.rxStall = s.fdebug.extractLsb' 0 1

/-- Two functions that make a wire out of a truth value. -/
theorem ofBool_eq (v : Bool) : BitVec.ofBool v = ofBool v := by cases v <;> rfl
/-- A wire that becomes a truth value and then a wire again is the same as before. -/
theorem ofBool_b (v : BitVec 1) : BitVec.ofBool (b v) = v := by revert v; decide

/-- If the slot `s` is connected to a machine with the registers `m` and the FIFOs `t` and `x`, it
shows the state of that machine in the model. -/
theorem shows_of (s : Slot) (m : Sm.Regs) (t x : Fifo.Regs) (ft fr : Fifo.In) (ht : InvF t) (hx : InvF x) (im : BitVec 5 → BitVec 16)
    (e1 : s.stalled = m.stalled) (e2 : s.osrCnt = m.osr_cnt) (e3 : s.isrCnt = m.isr_cnt) (e4 : s.pc = m.pc) (e5 : s.crc = m.crc)
    (e6 : s.instr = if b m.exec_valid then m.exec_pending else im m.pc)
    (e7 : s.rxf = if b (Fifo.out_empty fr x) then 0#32 else Fifo.out_rdata fr x)
    (e8 : s.txEmpty = Fifo.out_empty ft t) (e9 : s.txFull = Fifo.out_full ft t) (e10 : s.rxEmpty = Fifo.out_empty fr x)
    (e11 : s.rxFull = Fifo.out_full fr x) (e12 : s.txLevel = Fifo.out_level ft t) (e13 : s.rxLevel = Fifo.out_level fr x)
    (e14 : s.fdebug = m.f_txstall ++ m.f_txover ++ m.f_rxunder ++ m.f_rxstall) :
    Shows s (absM i0 m (absF t) (absF x)) (cfgR s.clkdiv s.exec s.shift s.pins s.poly) im := by
  obtain ⟨t1, t2, t3, -, -⟩ := out_eq ft t ht
  obtain ⟨x1, x2, x3, x4, -⟩ := out_eq fr x hx
  have lv : ∀ v : BitVec 3, BitVec.ofNat 4 v.toNat = 0#1 ++ v := by decide
  have fd : ∀ a b c d : BitVec 1, a = (a ++ b ++ c ++ d : BitVec 4).extractLsb' 3 1 ∧ b = (a ++ b ++ c ++ d : BitVec 4).extractLsb' 2 1 ∧
      c = (a ++ b ++ c ++ d : BitVec 4).extractLsb' 1 1 ∧ d = (a ++ b ++ c ++ d : BitVec 4).extractLsb' 0 1 := by decide
  obtain ⟨f1, f2, f3, f4⟩ := fd m.f_txstall m.f_txover m.f_rxunder m.f_rxstall
  constructor
  · rfl
  · show (ExecCtrl.ofWord (s.exec.setWidth 32)).toWord ||| ((BitVec.ofBool (b m.stalled)).setWidth 32 <<< 31) = _
    rw [exec_word, ofBool_b, e1]; generalize s.exec = e; generalize m.stalled = v; bv_decide
  · exact shift_word s.shift
  · show (m.pc.setWidth 32 ||| (BitVec.ofNat 32 m.isr_cnt.toNat <<< 8) ||| (BitVec.ofNat 32 m.osr_cnt.toNat <<< 16) : BitVec 32) = _
    rw [BitVec.ofNat_toNat, BitVec.ofNat_toNat, e2, e3, e4]
    generalize m.pc = p; generalize m.isr_cnt = q; generalize m.osr_cnt = v; bv_decide
  · show (match (if b m.exec_valid then some m.exec_pending else none : Option (BitVec 16)) with | some w => w | none => im m.pc).setWidth 32 = _
    rw [e6]
    rcases Bool.eq_false_or_eq_true (b m.exec_valid) with h | h <;> simp only [h, if_true, Bool.false_eq_true, if_false]
    · generalize m.exec_pending = w; bv_decide
    · generalize im m.pc = w; bv_decide
  · exact pins_word s.pins
  · rfl
  · exact e5.symm
  · show (if (absF x).isEmpty then 0 else (absF x).peek : Word) = _
    rw [e7, x1, b_ofBool]
    rcases Bool.eq_false_or_eq_true (absF x).isEmpty with h | h
    · rw [h]; rfl
    · rw [x4 h, h]; rfl
  · rw [e8, t1, ← ofBool_eq]; rfl
  · rw [e9, t2, ← ofBool_eq]; rfl
  · rw [e10, x1, ← ofBool_eq]; rfl
  · rw [e11, x2, ← ofBool_eq]; rfl
  · show BitVec.ofNat 4 (absF t).level = _
    rw [← t3, lv, e12]
  · show BitVec.ofNat 4 (absF x).level = _
    rw [← x3, lv, e13]
  · rw [e14, ← f1]; exact ofBool_b _
  · rw [e14, ← f2]; exact ofBool_b _
  · rw [e14, ← f3]; exact ofBool_b _
  · rw [e14, ← f4]; exact ofBool_b _

/-- The configuration registers of the slot without a machine have their reset values. -/
def Slot3 (r : Top.Regs) : Prop :=
  r.cfg_clkdiv_3 = 1#16 ∧ r.cfg_execctrl_3 = 992#21 ∧ r.cfg_shiftctrl_3 = 12#17 ∧ r.cfg_pinctrl_3 = 335544320#32 ∧ r.cfg_crcpoly_3 = 0#32

/-- After a reset, `Slot3` holds. -/
theorem slot3_reset : Slot3 Top.reset := ⟨rfl, rfl, rfl, rfl, rfl⟩
/-- No clock changes the configuration registers of the slot without a machine. -/
theorem slot3_next (i : Top.In) (r : Top.Regs) (h : Slot3 r) : Slot3 (Top.next i r) :=
  ⟨(TopEq.next_cfg_clkdiv_3 i r).trans h.1, (TopEq.next_cfg_execctrl_3 i r).trans h.2.1, (TopEq.next_cfg_shiftctrl_3 i r).trans h.2.2.1,
    (TopEq.next_cfg_pinctrl_3 i r).trans h.2.2.2.1, (TopEq.next_cfg_crcpoly_3 i r).trans h.2.2.2.2⟩

/-- The slot without a machine shows what the model has for a machine that isn't there. -/
theorem shows_slot3 (r : Top.Regs) (h : Slot3 r) (im : BitVec 5 → BitVec 16) (hi : im 0#5 = r.imem_0) : Shows (slot3 r) {} {} im := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold slot3
  rw [h1, h2, h3, h4, h5]
  constructor
  case instr =>
    show (im 0#5).setWidth 32 = 0#16 ++ r.imem_0
    rw [hi]; generalize r.imem_0 = w; bv_decide
  all_goals (dsimp only <;> decide)

/-! ### The register file -/

/-- Addresses outside 32 to 63 belong to no machine. -/
theorem smOfAddr_none (a : BitVec 7) (h : ¬ a.extractLsb' 5 2 = 1#2) : ChipState.smOfAddr a = none := by
  have : a < 32#7 ∨ 64#7 ≤ a := by bv_decide
  refine if_pos ?_
  rcases this with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- An address from 32 to 63 names a slot and one of its eight registers. -/
theorem slot_addr (a : BitVec 7) (h : a.extractLsb' 5 2 = 1#2) : a = 1#2 ++ a.extractLsb' 3 2 ++ a.extractLsb' 0 3 := by bv_decide

/-- One register of a machine, as the model reads it. -/
theorem slot_read (s : Slot) (st : ChipState) (k : Nat) (h : Shows s (st.sm k) (st.cfg k) st.imemFn) (j : BitVec 3) (a : BitVec 7)
    (ha : ChipState.smOfAddr a = some (k, j.toNat)) : (st.hostRead a).1 = s.read j := by
  have ne : ∀ q : BitVec 7, ChipState.smOfAddr q = none → ¬ a = q := fun q hq e => by rw [e, hq] at ha; exact absurd ha (by simp)
  have hx : ¬ (a.toNat ≥ 0x14 ∧ a.toNat < 0x18) := by
    intro ⟨_, y⟩
    unfold ChipState.smOfAddr at ha
    rw [if_pos (Or.inl (by omega))] at ha
    exact absurd ha (by simp)
  unfold ChipState.hostRead
  rw [if_neg (ne _ rfl), if_neg (ne _ rfl), if_neg (ne _ rfl), if_neg (ne _ rfl), if_neg (ne _ rfl), if_neg (ne _ rfl), if_neg (ne _ rfl),
    if_neg (ne _ rfl), if_neg (ne _ rfl), if_neg (ne _ rfl), if_neg (ne _ rfl), if_neg (ne _ rfl), if_neg (ne _ rfl), if_neg hx, ha]
  unfold Slot.read
  rcases bv3 j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.clkdiv
  · exact h.exec
  · exact h.shift
  · exact h.pc
  · exact h.instr
  · exact h.pins
  · exact h.poly
  · exact h.crc

/-- **What the model's host reads is what the read multiplexer shows**, for every address but
GPIO_IN. -/
theorem hostRead_eq (st : ChipState) (r : Top.Regs) (a : BitVec 7) (s0 s1 s2 s3 : Slot) (h0 : Shows s0 (st.sm 0) (st.cfg 0) st.imemFn)
    (h1 : Shows s1 (st.sm 1) (st.cfg 1) st.imemFn) (h2 : Shows s2 (st.sm 2) (st.cfg 2) st.imemFn) (h3 : Shows s3 (st.sm 3) (st.cfg 3) st.imemFn)
    (he : st.enabled = r.sm_enable) (hq : st.shared.irq = r.ch_irq_0) (hp : st.shared.pinsOut &&& 0x000FFFFF#32 = 0#12 ++ r.pins_out)
    (hd : st.shared.pinsDir.extractLsb' 0 8 = r.pins_dir) (hg : st.gpio = ⟨r.oe_inv, r.out_inv, r.in_inv⟩) (hn : a ≠ Reg.gpioIn) :
    (st.hostRead a).1 = readMux a r s0 s1 s2 s3 := by
  have z8 : ∀ v : BitVec 8, v.setWidth 32 = 0#24 ++ v := fun v => by bv_decide
  have h6 : ¬ a = 0x06#7 := hn
  unfold readMux
  by_cases c : a = 0x00#7
  · subst c; rw [if_pos rfl]; show st.enabled.setWidth 32 = _; rw [he]; generalize r.sm_enable = v; bv_decide
  rw [if_neg c]
  by_cases c : a = 0x01#7
  · subst c; rw [if_pos rfl, ← h0.txEmpty, ← h1.txEmpty, ← h2.txEmpty, ← h3.txEmpty, ← h0.txFull, ← h1.txFull, ← h2.txFull, ← h3.txFull,
      ← h0.rxEmpty, ← h1.rxEmpty, ← h2.rxEmpty, ← h3.rxEmpty, ← h0.rxFull, ← h1.rxFull, ← h2.rxFull, ← h3.rxFull]; rfl
  rw [if_neg c]
  by_cases c : a = 0x02#7
  · subst c; rw [if_pos rfl, ← h0.txStall, ← h1.txStall, ← h2.txStall, ← h3.txStall, ← h0.txOver, ← h1.txOver, ← h2.txOver, ← h3.txOver,
      ← h0.rxUnder, ← h1.rxUnder, ← h2.rxUnder, ← h3.rxUnder, ← h0.rxStall, ← h1.rxStall, ← h2.rxStall, ← h3.rxStall]; rfl
  rw [if_neg c]
  by_cases c : a = 0x03#7
  · subst c; rw [if_pos rfl, ← h0.txLevel, ← h1.txLevel, ← h2.txLevel, ← h3.txLevel, ← h0.rxLevel, ← h1.rxLevel, ← h2.rxLevel, ← h3.rxLevel]; rfl
  rw [if_neg c]
  by_cases c : a = 0x04#7
  · subst c; rw [if_pos rfl]; show st.shared.irq.setWidth 32 = _; rw [hq, z8]
  rw [if_neg c, if_neg h6]
  by_cases c : a = 0x07#7
  · subst c; rw [if_pos rfl]; exact hp
  rw [if_neg c]
  by_cases c : a = 0x08#7
  · subst c; rw [if_pos rfl]; show (st.shared.pinsDir.extractLsb' 0 8).setWidth 32 = _; rw [hd, z8]
  rw [if_neg c]
  by_cases c : a = 0x09#7
  · subst c; rw [if_pos rfl]; show st.gpio.oeInv.setWidth 32 = _; rw [hg, z8]
  rw [if_neg c]
  by_cases c : a = 0x0A#7
  · subst c; rw [if_pos rfl]; show st.gpio.outInv.setWidth 32 = _; rw [hg]; show r.out_inv.setWidth 32 = _; generalize r.out_inv = v; bv_decide
  rw [if_neg c]
  by_cases c : a = 0x0B#7
  · subst c; rfl
  rw [if_neg c]
  by_cases c : a = 0x0C#7
  · subst c; rfl
  rw [if_neg c]
  by_cases c : a = 0x0D#7
  · subst c; rw [if_pos rfl]; show st.gpio.inInv.setWidth 32 = _; rw [hg]; show r.in_inv.setWidth 32 = _; generalize r.in_inv = v; bv_decide
  rw [if_neg c]
  have rx : ∀ (s : SMState) (k : Nat) (b : Bool), (if b then (0, st.setSM k { s with rxUnder := true }) else (s.rx.peek, st.setSM k { s with rx := s.rx.drop }) :
      Word × ChipState).1 = if b then 0 else s.rx.peek := fun _ _ b => by cases b <;> rfl
  by_cases c : a = 0x14#7
  · subst c; rw [if_pos rfl, ← h0.rxf]; exact rx (st.sm 0) 0 _
  rw [if_neg c]
  by_cases c : a = 0x15#7
  · subst c; rw [if_pos rfl, ← h1.rxf]; exact rx (st.sm 1) 1 _
  rw [if_neg c]
  by_cases c : a = 0x16#7
  · subst c; rw [if_pos rfl, ← h2.rxf]; exact rx (st.sm 2) 2 _
  rw [if_neg c]
  by_cases c : a = 0x17#7
  · subst c; rw [if_pos rfl, ← h3.rxf]; exact rx (st.sm 3) 3 _
  rw [if_neg c]
  by_cases c : a.extractLsb' 5 2 = 1#2
  · rw [if_pos c]
    have e := slot_addr a c
    generalize a.extractLsb' 3 2 = k at *; generalize a.extractLsb' 0 3 = j at *
    subst e
    have sa : ∀ (k : BitVec 2) (j : BitVec 3), ChipState.smOfAddr (1#2 ++ k ++ j) = some (k.toNat, j.toNat) := by decide
    rcases bv2 k with rfl | rfl | rfl | rfl
    · exact slot_read s0 st 0 h0 j _ (sa _ _)
    · exact slot_read s1 st 1 h1 j _ (sa _ _)
    · exact slot_read s2 st 2 h2 j _ (sa _ _)
    · exact slot_read s3 st 3 h3 j _ (sa _ _)
  · rw [if_neg c]
    have hx : ¬ (a.toNat ≥ 0x14 ∧ a.toNat < 0x18) := by
      intro ⟨x, y⟩
      have : a.toNat = 20 ∨ a.toNat = 21 ∨ a.toNat = 22 ∨ a.toNat = 23 := by omega
      rcases this with e | e | e | e
      · exact absurd (BitVec.eq_of_toNat_eq (y := 20#7) e) (by assumption)
      · exact absurd (BitVec.eq_of_toNat_eq (y := 21#7) e) (by assumption)
      · exact absurd (BitVec.eq_of_toNat_eq (y := 22#7) e) (by assumption)
      · exact absurd (BitVec.eq_of_toNat_eq (y := 23#7) e) (by assumption)
    unfold ChipState.hostRead
    rw [if_neg (by assumption), if_neg (by assumption), if_neg (by assumption), if_neg (by assumption), if_neg (by assumption), if_neg hn,
      if_neg (by assumption), if_neg (by assumption), if_neg (by assumption), if_neg (by assumption), if_neg (by assumption), if_neg (by assumption),
      if_neg (by assumption), if_neg hx, smOfAddr_none a c]
    rfl

/-- **The chip answers a host read as the model does.** `c` are the chip's registers, `w` the levels
on its wires in one clock, and `a` the address that the SPI port presents. GPIO_IN is left out,
because its bits for the output pins depend on what the model takes as the level of those pads. -/
theorem read_eq (c : Regs) (w : Wires) (hw : Wired w c) (st : ChipState) (h : Holds c st) (h3 : Slot3 c.top) (a : BitVec 7)
    (ha : w.top.u_spi_addr = a) (hn : a ≠ Reg.gpioIn) : Top.out_u_spi_rdata w.top c.top = (st.hostRead a).1 := by
  obtain ⟨⟨⟨ht0, ht1, ht2⟩, hx0, hx1, hx2⟩, sh, y1, y2, hs, hy1, hy2, rfl⟩ := h
  have im : ∀ p : BitVec 5, (absC c sh y1 y2).imemFn p = imemR c.top ⟨p.toNat, p.isLt⟩ := fun p => imemFn_mk _ _ _ _ _ _ _ _ _ _ _ _ p
  have fe0 : w.i0.imem_data = (absC c sh y1 y2).imemFn c.m0.pc := by
    rw [congrArg Sm.In.imem_data hw.i0, TopEq.o_sm_0_u_sm_imem_data, hw.sm_0_u_sm_imem_addr, im]; exact (fetch_eq _ _).symm
  have fe1 : w.i1.imem_data = (absC c sh y1 y2).imemFn c.m1.pc := by
    rw [congrArg Sm.In.imem_data hw.i1, TopEq.o_sm_1_u_sm_imem_data, hw.sm_1_u_sm_imem_addr, im]; exact (fetch_eq _ _).symm
  have fe2 : w.i2.imem_data = (absC c sh y1 y2).imemFn c.m2.pc := by
    rw [congrArg Sm.In.imem_data hw.i2, TopEq.o_sm_2_u_sm_imem_data, hw.sm_2_u_sm_imem_addr, im]; exact (fetch_eq _ _).symm
  rw [rdata_eq, ha]
  symm
  apply hostRead_eq _ _ _ _ _ _ _ _ _ _ _ rfl hs.irq _ _ rfl hn
  · exact shows_of (slot0 w.top c.top) c.m0 c.t0 c.x0 w.ft0 w.fr0 ht0 hx0 _ hw.sm_0_u_sm_stalled_o hw.sm_0_u_sm_osr_cnt_o hw.sm_0_u_sm_isr_cnt_o
      hw.sm_0_u_sm_pc_o hw.sm_0_u_sm_crc_o ((hw.sm_0_u_sm_instr_o.trans (Sm0Eq.out_instr_o _ _)).trans (by rw [← fe0]; rfl))
      ((hw.sm_0_u_sm_rxf_rdata.trans (Sm0Eq.out_rxf_rdata _ _)).trans (by rw [hw.i0]; rfl))
      (hw.sm_0_u_sm_tx_empty.trans (by rw [hw.i0]; rfl)) (hw.sm_0_u_sm_tx_full.trans (by rw [hw.i0]; rfl))
      (hw.sm_0_u_sm_rx_empty.trans (by rw [hw.i0]; rfl)) (hw.sm_0_u_sm_rx_full.trans (by rw [hw.i0]; rfl))
      (hw.sm_0_u_sm_tx_level.trans (by rw [hw.i0]; rfl)) (hw.sm_0_u_sm_rx_level.trans (by rw [hw.i0]; rfl)) hw.sm_0_u_sm_fdebug
  · exact shows_of (slot1 w.top c.top) c.m1 c.t1 c.x1 w.ft1 w.fr1 ht1 hx1 _ hw.sm_1_u_sm_stalled_o hw.sm_1_u_sm_osr_cnt_o hw.sm_1_u_sm_isr_cnt_o
      hw.sm_1_u_sm_pc_o hw.sm_1_u_sm_crc_o ((hw.sm_1_u_sm_instr_o.trans (Sm1Eq.out_instr_o _ _)).trans (by rw [← fe1]; rfl))
      ((hw.sm_1_u_sm_rxf_rdata.trans (Sm1Eq.out_rxf_rdata _ _)).trans (by rw [hw.i1]; rfl))
      (hw.sm_1_u_sm_tx_empty.trans (by rw [hw.i1]; rfl)) (hw.sm_1_u_sm_tx_full.trans (by rw [hw.i1]; rfl))
      (hw.sm_1_u_sm_rx_empty.trans (by rw [hw.i1]; rfl)) (hw.sm_1_u_sm_rx_full.trans (by rw [hw.i1]; rfl))
      (hw.sm_1_u_sm_tx_level.trans (by rw [hw.i1]; rfl)) (hw.sm_1_u_sm_rx_level.trans (by rw [hw.i1]; rfl)) hw.sm_1_u_sm_fdebug
  · exact shows_of (slot2 w.top c.top) c.m2 c.t2 c.x2 w.ft2 w.fr2 ht2 hx2 _ hw.sm_2_u_sm_stalled_o hw.sm_2_u_sm_osr_cnt_o hw.sm_2_u_sm_isr_cnt_o
      hw.sm_2_u_sm_pc_o hw.sm_2_u_sm_crc_o ((hw.sm_2_u_sm_instr_o.trans (Sm2Eq.out_instr_o _ _)).trans (by rw [← fe2]; rfl))
      ((hw.sm_2_u_sm_rxf_rdata.trans (Sm2Eq.out_rxf_rdata _ _)).trans (by rw [hw.i2]; rfl))
      (hw.sm_2_u_sm_tx_empty.trans (by rw [hw.i2]; rfl)) (hw.sm_2_u_sm_tx_full.trans (by rw [hw.i2]; rfl))
      (hw.sm_2_u_sm_rx_empty.trans (by rw [hw.i2]; rfl)) (hw.sm_2_u_sm_rx_full.trans (by rw [hw.i2]; rfl))
      (hw.sm_2_u_sm_tx_level.trans (by rw [hw.i2]; rfl)) (hw.sm_2_u_sm_rx_level.trans (by rw [hw.i2]; rfl)) hw.sm_2_u_sm_fdebug
  · exact shows_slot3 c.top h3 _ (im 0#5)
  · have := hs.out
    change sh.pinsOut &&& 0x000FFFFF#32 = (0#12 ++ c.top.pins_out) &&& 0x000FFFFF#32 at this
    show sh.pinsOut &&& 0x000FFFFF#32 = _
    rw [this]; generalize c.top.pins_out = v; bv_decide
  · have := hs.dir
    change sh.pinsDir &&& 0x000000FF#32 = (0#24 ++ c.top.pins_dir) &&& 0x000000FF#32 at this
    show sh.pinsDir.extractLsb' 0 8 = _
    revert this; generalize c.top.pins_dir = v; generalize sh.pinsDir = u; intro this; bv_decide

end Rtl.Chip
