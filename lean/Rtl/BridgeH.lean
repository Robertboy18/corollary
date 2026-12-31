import Rtl.BridgeG
set_option linter.all false

/-!
# Matching clock behavior

Around an execution cycle there's the rest of a clock: the divider, what the host does, and the
flags that tell the host about full and empty FIFOs. This file says what the host can do to one
machine (`MOp`), which wires carry it (`Drives`), and which model state the Verilog's registers hold
(`absM`). `core_eq` is the machine's part of the clock. `Rtl.BridgeI` adds the host's write.
-/

namespace Rtl.Bridge
open Corollary
open Rtl.Sm (In Regs)
open Rtl.Spec (R Ctl b ofBool hostPop envOf ctlOf workOf core due)

/-- What the host does in a clock, as one machine sees it. -/
inductive MOp where
  | none
  | rxPop
  | ctrl (restart clkRestart : Bool)
  | fdebug (rxStall rxUnder txOver txStall : Bool)
  | txPush (v : Word)
  | pc (v : BitVec 5)
  | exec (v : BitVec 16)
  | crc (v : Word)

/-- What a host read does to a machine, before it runs (`ChipState.hostRead`). -/
def preM (op : MOp) (s : SMState) : SMState :=
  match op with
  | .rxPop => if s.rx.isEmpty then { s with rxUnder := true } else { s with rx := s.rx.drop }
  | _ => s

/-- What a host write does to a machine, after it has run (`ChipState.hostWrite`). -/
def postM (op : MOp) (s : SMState) : SMState :=
  match op with
  | .ctrl r c =>
      let s := if r then s.restart else s
      if c then { s with divCount := 0 } else s
  | .fdebug a u v t =>
      { s with rxStall := s.rxStall && !a, rxUnder := s.rxUnder && !u, txOver := s.txOver && !v,
               txStall := s.txStall && !t }
  | .txPush v => if s.tx.isFull then { s with txOver := true } else { s with tx := s.tx.push v }
  | .pc v => { s with pc := v }
  | .exec v => { s with execPending := some v, hostExec := true }
  | .crc v => { s with crc := v }
  | _ => s

/-- `ChipState.stepSM` for one machine by itself. -/
def clockM (cfg : SMConfig) (k : Nat) (env : SMEnv) (en : Bool) (sh : Shared) (s : SMState) : SMState × Shared :=
  let divHit := en && s.divCount = 0
  let (s1, sh1) := if s.hostExec || divHit then SM.tick cfg k env sh s else (s, sh)
  let divCount := if en then (if s1.divCount = 0 then cfg.div - 1 else s1.divCount - 1) else s1.divCount
  ({ s1 with divCount := divCount }, sh1)

/-- `ChipState.stepSM` for machine `k` is `clockM` on that machine and the shared pins. -/
theorem stepSM_def (st : ChipState) (view : Word) (k : Nat) :
    st.stepSM view k =
      { (st.setSM k (clockM (st.cfg k) k { pinsIn := view, imem := st.imemFn } (st.enabled.getLsbD k) st.shared
          (st.sm k)).1) with
        shared := (clockM (st.cfg k) k { pinsIn := view, imem := st.imemFn } (st.enabled.getLsbD k) st.shared
          (st.sm k)).2 } := rfl

/-- The wires that bring `op` to a machine. Data wires that `op` doesn't use can have any value. -/
def Drives (op : MOp) (i : In) : Prop :=
  i.restart = (match op with | .ctrl r _ => ofBool r | _ => 0#1) ∧
  i.clkdiv_restart = (match op with | .ctrl _ c => ofBool c | _ => 0#1) ∧
  i.host_exec_we = (match op with | .exec _ => 1#1 | _ => 0#1) ∧
  i.host_pc_we = (match op with | .pc _ => 1#1 | _ => 0#1) ∧
  i.host_crc_we = (match op with | .crc _ => 1#1 | _ => 0#1) ∧
  i.txf_we = (match op with | .txPush _ => 1#1 | _ => 0#1) ∧
  i.rxf_re = (match op with | .rxPop => 1#1 | _ => 0#1) ∧
  i.fdebug_clr = (match op with | .fdebug a u v t => ofBool t ++ ofBool v ++ ofBool u ++ ofBool a | _ => 0#4) ∧
  (match op with
    | .exec v => i.host_exec_data = v | .pc v => i.host_pc_data = v | .crc v => i.host_crc_data = v
    | .txPush v => i.txf_wdata = v | _ => True)

/-- The outputs of the two FIFOs when `tx` and `rx` are in them. -/
structure Ports (i : In) (tx rx : Fifo) : Prop where
  txEmpty : i.u_tx_empty = ofBool tx.isEmpty
  txFull : i.u_tx_full = ofBool tx.isFull
  txLevel : i.u_tx_level.toNat = tx.level
  txHead : tx.isEmpty = false → i.u_tx_rdata = tx.peek
  txLe : tx.level ≤ 4
  rxEmpty : i.u_rx_empty = ofBool rx.isEmpty
  rxFull : i.u_rx_full = ofBool rx.isFull
  rxLevel : i.u_rx_level.toNat = rx.level
  rxLe : rx.level ≤ 4

/-- A truth value that becomes a wire and then a truth value again is the same as before. -/
theorem b_ofBool (v : Bool) : b (ofBool v) = v := by cases v <;> rfl
/-- A low wire is false. -/
theorem b0 : b 0#1 = false := rfl
/-- A high wire is true. -/
theorem b1 : b 1#1 = true := rfl

/-- A FIFO that isn't empty has at least one word. -/
theorem level_pos (f : Fifo) (h : f.isEmpty = false) : 0 < f.level := by
  unfold Fifo.level Fifo.isEmpty at *; cases hd : f.data with
  | nil => simp [hd] at h
  | cons a l => simp
/-- Taking a word out leaves one less. -/
theorem drop_level (f : Fifo) : f.drop.level = f.level - 1 := by simp [Fifo.drop, Fifo.level]
/-- A FIFO is full from four words on. -/
theorem full_iff (f : Fifo) : f.isFull = decide (4 ≤ f.level) := rfl

/-- The RX FIFO as the machine sees it, after the host has taken its word. -/
def rx1 (i : In) (rx : Fifo) : Fifo := if hostPop i then rx.drop else rx

/-- With the FIFOs' outputs at its inputs, the machine sees what is in them, the host's read
included. -/
theorem sees_of_ports (i : In) (tx rx : Fifo) (h : Ports i tx rx) : Sees (envOf i) tx (rx1 i rx) where
  txEmpty := by show b i.u_tx_empty = _; rw [h.txEmpty, b_ofBool]
  txLevel := h.txLevel
  txHead := h.txHead
  rxFull := by
    show (b i.u_rx_full && !hostPop i) = _
    rw [h.rxFull, b_ofBool]
    unfold rx1
    rcases Bool.eq_false_or_eq_true (hostPop i) with hp | hp <;> simp only [hp]
    · have := h.rxLe; rw [full_iff, full_iff]; simp only [if_true, drop_level]
      simp; omega
    · simp
  rxLevel := by
    show ((if hostPop i then i.u_rx_level - 1#3 else i.u_rx_level) : BitVec 3).toNat = _
    unfold rx1
    rcases Bool.eq_false_or_eq_true (hostPop i) with hp | hp <;> simp only [hp]
    · have he : rx.isEmpty = false := by
        have h1 := hp; unfold hostPop at h1; rw [h.rxEmpty, b_ofBool] at h1; simp at h1; simpa using h1.2
      have := level_pos rx he
      have hl := h.rxLevel
      have := i.u_rx_level.isLt
      simp only [if_true, drop_level]
      rw [← hl, BitVec.toNat_sub]; simp; omega
    · simpa using h.rxLevel

/-- The model's machine that the registers `r` and the FIFO contents stand for. (`i` isn't used.) -/
def absM (i : In) (r : Regs) (tx rx : Fifo) : SMState :=
  smOf (ctlOf r) (workOf i r) ⟨r.div_count.toNat, b r.f_txover, b r.f_rxunder⟩ tx rx

/-- The settings that the configuration registers hold. -/
def cfgM (i : In) : SMConfig := cfgOf (envOf i) i.cfg_clkdiv

/-- The settings `cfgM` are the ones that the model unpacks from the same words. -/
theorem cfgM_eq (i : In) : cfgM i =
    { clkdiv := i.cfg_clkdiv
      exec := ExecCtrl.ofWord (i.cfg_execctrl.setWidth 32)
      shift := ShiftCtrl.ofWord (i.cfg_shiftctrl.setWidth 32)
      pins := PinCtrl.ofWord i.cfg_pinctrl
      crcPoly := i.cfg_crcpoly } := by
  have he : ∀ (w : BitVec 21) (k n : Nat), k + n ≤ 21 → (w.setWidth 32).extractLsb' k n = w.extractLsb' k n := by
    intro w k n h; ext j hj; simp; omega
  have hs : ∀ (w : BitVec 17) (k n : Nat), k + n ≤ 17 → (w.setWidth 32).extractLsb' k n = w.extractLsb' k n := by
    intro w k n h; ext j hj; simp; omega
  have hb : ∀ {n : Nat} (w : BitVec n) (k : Nat), Spec.bit w k = w.getLsbD k := fun w k => bit1 w k
  unfold cfgM cfgOf envOf ExecCtrl.ofWord ShiftCtrl.ofWord PinCtrl.ofWord
  simp only [hb]
  rw [he _ 0 5 (by omega), he _ 5 5 (by omega), he _ 10 5 (by omega), he _ 18 3 (by omega),
    hs _ 4 5 (by omega), hs _ 9 5 (by omega)]
  simp

variable (i : In) (r : Regs) (tx rx : Fifo) (env : SMEnv) (k : BitVec 2)

/-- **The machine's part of the clock agrees.** -/
theorem core_eq (h : Ports i tx rx) (hp : env.pinsIn = i.pins_in) (hf : env.imem r.pc = i.imem_data) (o : Rest)
    (ho : o.div = r.div_count.toNat) :
    let s := smOf (ctlOf r) (workOf i r) o tx (rx1 i rx)
    (if s.hostExec || (b i.en && s.divCount = 0) then SM.tick (cfgM i) k.toNat env (shOf (workOf i r)) s
      else (s, shOf (workOf i r))) =
      (smOf (core k i r).1 (core k i r).2 o (if (core k i r).2.txPop then tx.drop else tx)
        (rxOf (core k i r).2 (rx1 i rx)), shOf (core k i r).2) := by
  have hdue : ((smOf (ctlOf r) (workOf i r) o tx (rx1 i rx)).hostExec ||
      (b i.en && (smOf (ctlOf r) (workOf i r) o tx (rx1 i rx)).divCount = 0)) = due i r := by
    show (b r.host_exec || (b i.en && decide (o.div = 0))) = (b r.host_exec || (b i.en && r.div_count == 0#16))
    have : decide (o.div = 0) = (r.div_count == 0#16) := by
      rw [ho, Bool.eq_iff_iff]; simp [BitVec.toNat_eq]
    rw [this]
  have hfresh : Fresh (workOf i r) := ⟨rfl, rfl, rfl, rfl⟩
  intro s
  show (if ((smOf (ctlOf r) (workOf i r) o tx (rx1 i rx)).hostExec ||
      (b i.en && (smOf (ctlOf r) (workOf i r) o tx (rx1 i rx)).divCount = 0)) = true then _ else _) = _
  rw [hdue]
  unfold core
  rcases Bool.eq_false_or_eq_true (due i r) with hd | hd
  · simp only [hd, if_true]
    exact tick_eq (envOf i) i.cfg_clkdiv (ctlOf r) (workOf i r) o tx (rx1 i rx) env hfresh rfl
      (sees_of_ports i tx rx h) hp hf k
  · simp only [hd, Bool.false_eq_true, if_false]
    rfl

end Rtl.Bridge
