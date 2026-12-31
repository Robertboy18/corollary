import Std.Tactic.BVDecide
import Rtl.ChipB
import Rtl.PinsRel
import Rtl.TopEq0
import Rtl.TopEq1
import Rtl.TopEq2
import Rtl.TopEq3
set_option linter.all false
set_option maxRecDepth 10000

/-!
# Breaking down a clock cycle

`Rtl.ChipD` proves that one clock of the chip is one step of the model. This file has what that
needs besides the machines themselves. The wires from the SPI port say what the host does. The
registers of the top module hold the settings and the program. And the three machines run one after
the other within a clock, each with the pins and interrupt flags as the one before left them.
-/

namespace Rtl.Chip
open Corollary
open Rtl.Bridge (MOp preM postM clockM stepSM_def Drives absM absF InvF cfgM cfgM_eq bit1)
open Rtl.Spec (b ofBool)

/-- What the wires from the SPI port say in this clock: the host operation `op`, or none. -/
def Carries (op : Option HostOp) (t : Top.In) : Prop :=
  match op with
  | none => t.u_spi_wr_strobe = 0#1 ∧ t.u_spi_rd_strobe = 0#1
  | some (.read a) => t.u_spi_wr_strobe = 0#1 ∧ t.u_spi_rd_strobe = 1#1 ∧ t.u_spi_addr = a
  | some (.write a v) => t.u_spi_wr_strobe = 1#1 ∧ t.u_spi_rd_strobe = 0#1 ∧ t.u_spi_addr = a ∧ t.u_spi_wdata = v

/-- Bit `k` of a vector, as a wire, is the vector of just this bit. -/
theorem eb {n : Nat} (v : BitVec n) (k : Nat) : ofBool (v.getLsbD k) = v.extractLsb' k 1 := by
  have h := bit1 v k
  have : ∀ x : BitVec 1, ofBool (x == 1#1) = x := by decide
  rw [← h, this]
/-- The vector of just the bit `k`, as a truth value, says whether this bit is set. -/
theorem b_ex {n : Nat} (v : BitVec n) (k : Nat) : b (v.extractLsb' k 1) = v.getLsbD k := bit1 v k

/-- If the wires into machine `k` are decoded from those of the SPI port as in the netlist (`h1` to
`d4`), they carry the host's operation as that machine sees it. -/
theorem drives (k : Nat) (hk : k = 0 ∨ k = 1 ∨ k = 2) (op : Option HostOp) (t : Top.In) (hc : Carries op t) (i : Sm.In)
    (h1 : i.restart = if t.u_spi_wr_strobe = 1#1 ∧ t.u_spi_addr = 0#7 then t.u_spi_wdata.extractLsb' (4 + k) 1 else 0#1)
    (h2 : i.clkdiv_restart = if t.u_spi_wr_strobe = 1#1 ∧ t.u_spi_addr = 0#7 then t.u_spi_wdata.extractLsb' (8 + k) 1 else 0#1)
    (h3 : i.host_exec_we = if t.u_spi_wr_strobe = 1#1 ∧ t.u_spi_addr = BitVec.ofNat 7 (32 + 8 * k + 4) then 1#1 else 0#1)
    (h4 : i.host_pc_we = if t.u_spi_wr_strobe = 1#1 ∧ t.u_spi_addr = BitVec.ofNat 7 (32 + 8 * k + 3) then 1#1 else 0#1)
    (h5 : i.host_crc_we = if t.u_spi_wr_strobe = 1#1 ∧ t.u_spi_addr = BitVec.ofNat 7 (32 + 8 * k + 7) then 1#1 else 0#1)
    (h6 : i.txf_we = if t.u_spi_wr_strobe = 1#1 ∧ t.u_spi_addr = BitVec.ofNat 7 (16 + k) then 1#1 else 0#1)
    (h7 : i.rxf_re = if t.u_spi_rd_strobe = 1#1 ∧ t.u_spi_addr = BitVec.ofNat 7 (20 + k) then 1#1 else 0#1)
    (h8 : i.fdebug_clr = if t.u_spi_wr_strobe = 1#1 ∧ t.u_spi_addr = 2#7 then
      t.u_spi_wdata.extractLsb' (24 + k) 1 ++ t.u_spi_wdata.extractLsb' (16 + k) 1 ++ t.u_spi_wdata.extractLsb' (8 + k) 1 ++
        t.u_spi_wdata.extractLsb' k 1 else 0#4)
    (d1 : i.host_exec_data = t.u_spi_wdata.extractLsb' 0 16) (d2 : i.host_pc_data = t.u_spi_wdata.extractLsb' 0 5)
    (d3 : i.host_crc_data = t.u_spi_wdata) (d4 : i.txf_wdata = t.u_spi_wdata) :
    Drives (opFor k op) i := by
  cases op with
  | none =>
      obtain ⟨hw, hr⟩ := hc
      have w0 : ∀ a : BitVec 7, ¬ (t.u_spi_wr_strobe = 1#1 ∧ t.u_spi_addr = a) := by intro a h; rw [hw] at h; exact absurd h.1 (by decide)
      have r0 : ∀ a : BitVec 7, ¬ (t.u_spi_rd_strobe = 1#1 ∧ t.u_spi_addr = a) := by intro a h; rw [hr] at h; exact absurd h.1 (by decide)
      rw [if_neg (w0 _)] at h1 h2 h3 h4 h5 h6 h8; rw [if_neg (r0 _)] at h7
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, trivial⟩
  | some o =>
    cases o with
    | read a =>
        obtain ⟨hw, hr, ha⟩ := hc
        have w0 : ∀ a : BitVec 7, ¬ (t.u_spi_wr_strobe = 1#1 ∧ t.u_spi_addr = a) := by intro a h; rw [hw] at h; exact absurd h.1 (by decide)
        rw [if_neg (w0 _)] at h1 h2 h3 h4 h5 h6 h8
        unfold opFor; dsimp only
        by_cases hq : a = BitVec.ofNat 7 (20 + k)
        · rw [if_pos hq]; rw [if_pos ⟨hr, ha.trans hq⟩] at h7
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, trivial⟩
        · rw [if_neg hq]; rw [if_neg (fun h => hq (ha.symm.trans h.2))] at h7
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, trivial⟩
    | write a v =>
        obtain ⟨hw, hr, ha, hv⟩ := hc
        have r0 : ∀ a : BitVec 7, ¬ (t.u_spi_rd_strobe = 1#1 ∧ t.u_spi_addr = a) := by intro a h; rw [hr] at h; exact absurd h.1 (by decide)
        rw [if_neg (r0 _)] at h7
        have hit : ∀ {n : Nat} {x y : BitVec n} {q : BitVec 7}, a = q →
            (if t.u_spi_wr_strobe = 1#1 ∧ t.u_spi_addr = q then x else y) = x := by
          intro n x y q e; exact if_pos ⟨hw, ha.trans e⟩
        have miss : ∀ {n : Nat} {x y : BitVec n} {q : BitVec 7}, a ≠ q →
            (if t.u_spi_wr_strobe = 1#1 ∧ t.u_spi_addr = q then x else y) = y := by
          intro n x y q e; exact if_neg (fun h => e (ha.symm.trans h.2))
        rw [hv] at h1 h2 h8 d1 d2 d3 d4
        unfold opFor; dsimp only
        by_cases a0 : a = 0#7
        · rw [if_pos a0]
          have ne : ∀ q : BitVec 7, q ≠ 0#7 → a ≠ q := by intro q hq e; exact hq (e.symm.trans a0)
          rw [hit a0] at h1 h2
          rw [miss (ne _ (by rcases hk with rfl | rfl | rfl <;> decide))] at h3 h4 h5 h6 h8
          exact ⟨h1.trans (eb v _).symm, h2.trans (eb v _).symm, h3, h4, h5, h6, h7, h8, trivial⟩
        rw [if_neg a0]; rw [miss a0] at h1 h2
        by_cases a2 : a = 2#7
        · rw [if_pos a2]
          have ne : ∀ q : BitVec 7, q ≠ 2#7 → a ≠ q := by intro q hq e; exact hq (e.symm.trans a2)
          rw [hit a2] at h8
          rw [miss (ne _ (by rcases hk with rfl | rfl | rfl <;> decide))] at h3 h4 h5 h6
          refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, trivial⟩
          show i.fdebug_clr = ofBool (v.getLsbD (24 + k)) ++ ofBool (v.getLsbD (16 + k)) ++ ofBool (v.getLsbD (8 + k)) ++ ofBool (v.getLsbD k)
          rw [eb, eb, eb, eb]; exact h8
        rw [if_neg a2]; rw [miss a2] at h8
        by_cases a3 : a = BitVec.ofNat 7 (16 + k)
        · rw [if_pos a3]
          have ne : ∀ q : BitVec 7, q ≠ BitVec.ofNat 7 (16 + k) → a ≠ q := by intro q hq e; exact hq (e.symm.trans a3)
          rw [hit a3] at h6
          rw [miss (ne _ (by rcases hk with rfl | rfl | rfl <;> decide))] at h3 h4 h5
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, d4⟩
        rw [if_neg a3]; rw [miss a3] at h6
        by_cases a4 : a = BitVec.ofNat 7 (32 + 8 * k + 3)
        · rw [if_pos a4]
          have ne : ∀ q : BitVec 7, q ≠ BitVec.ofNat 7 (32 + 8 * k + 3) → a ≠ q := by intro q hq e; exact hq (e.symm.trans a4)
          rw [hit a4] at h4
          rw [miss (ne _ (by rcases hk with rfl | rfl | rfl <;> decide))] at h3 h5
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, d2⟩
        rw [if_neg a4]; rw [miss a4] at h4
        by_cases a5 : a = BitVec.ofNat 7 (32 + 8 * k + 4)
        · rw [if_pos a5]
          have ne : ∀ q : BitVec 7, q ≠ BitVec.ofNat 7 (32 + 8 * k + 4) → a ≠ q := by intro q hq e; exact hq (e.symm.trans a5)
          rw [hit a5] at h3
          rw [miss (ne _ (by rcases hk with rfl | rfl | rfl <;> decide))] at h5
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, d1⟩
        rw [if_neg a5]; rw [miss a5] at h3
        by_cases a6 : a = BitVec.ofNat 7 (32 + 8 * k + 7)
        · rw [if_pos a6]; rw [hit a6] at h5
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, d3⟩
        rw [if_neg a6]; rw [miss a6] at h5
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, trivial⟩

/-! ## Registers of the top module -/

/-- The settings that the five configuration registers of a machine hold. -/
def cfgR (d : BitVec 16) (e : BitVec 21) (s : BitVec 17) (p c : Word) : SMConfig :=
  { clkdiv := d, exec := ExecCtrl.ofWord (e.setWidth 32), shift := ShiftCtrl.ofWord (s.setWidth 32)
    pins := PinCtrl.ofWord p, crcPoly := c }

/-- Only the low 21 bits of EXECCTRL mean anything, and those are the ones that the Verilog keeps. -/
theorem exec_trunc (v : Word) : ExecCtrl.ofWord ((v.extractLsb' 0 21).setWidth 32) = ExecCtrl.ofWord v := by
  unfold ExecCtrl.ofWord; congr 1 <;> first | bv_decide | (simp)
/-- Only the low 17 bits of SHIFTCTRL mean anything, and those are the ones that the Verilog keeps. -/
theorem shift_trunc (v : Word) : ShiftCtrl.ofWord ((v.extractLsb' 0 17).setWidth 32) = ShiftCtrl.ofWord v := by
  unfold ShiftCtrl.ofWord; congr 1 <;> first | bv_decide | (simp)

/-- A register at address `q`, after the operation `op`: the new value if that's where the host
writes, the old one otherwise. -/
theorem reg_eq {n : Nat} (op : Option HostOp) (t : Top.In) (hc : Carries op t) (q : BitVec 7) (f : Word → BitVec n) (x : BitVec n) :
    (if t.u_spi_wr_strobe = 1#1 ∧ t.u_spi_addr = q then f t.u_spi_wdata else x) =
      match op with | some (.write a v) => if a = q then f v else x | _ => x := by
  cases op with
  | none => exact if_neg (fun h => absurd (hc.1.symm.trans h.1) (by decide))
  | some o => cases o with
    | read a => exact if_neg (fun h => absurd (hc.1.symm.trans h.1) (by decide))
    | write a v =>
        obtain ⟨hw, -, ha, hv⟩ := hc
        dsimp only; rw [hw, ha, hv]
        by_cases h : a = q
        · rw [if_pos ⟨rfl, h⟩, if_pos h]
        · rw [if_neg (fun g => h g.2), if_neg h]

/-- After the operation `op` the five configuration registers of machine `k` hold the model's
settings. -/
theorem cfg_eq (k : Nat) (op : Option HostOp) (t : Top.In) (hc : Carries op t) (d : BitVec 16) (e : BitVec 21) (s : BitVec 17) (p c : Word) :
    cfgR (if t.u_spi_wr_strobe = 1#1 ∧ t.u_spi_addr = BitVec.ofNat 7 (32 + 8 * k) then t.u_spi_wdata.extractLsb' 0 16 else d)
      (if t.u_spi_wr_strobe = 1#1 ∧ t.u_spi_addr = BitVec.ofNat 7 (32 + 8 * k + 1) then t.u_spi_wdata.extractLsb' 0 21 else e)
      (if t.u_spi_wr_strobe = 1#1 ∧ t.u_spi_addr = BitVec.ofNat 7 (32 + 8 * k + 2) then t.u_spi_wdata.extractLsb' 0 17 else s)
      (if t.u_spi_wr_strobe = 1#1 ∧ t.u_spi_addr = BitVec.ofNat 7 (32 + 8 * k + 5) then t.u_spi_wdata else p)
      (if t.u_spi_wr_strobe = 1#1 ∧ t.u_spi_addr = BitVec.ofNat 7 (32 + 8 * k + 6) then t.u_spi_wdata else c) =
    cfgW k op (cfgR d e s p c) := by
  rw [reg_eq op t hc _ (fun w => w.extractLsb' 0 16), reg_eq op t hc _ (fun w => w.extractLsb' 0 21),
    reg_eq op t hc _ (fun w => w.extractLsb' 0 17), reg_eq op t hc _ (fun w => w), reg_eq op t hc _ (fun w => w)]
  cases op with
  | none => rfl
  | some o => cases o with
    | read a => rfl
    | write a v =>
        have he : ExecCtrl.ofWord ((if a = BitVec.ofNat 7 (32 + 8 * k + 1) then v.extractLsb' 0 21 else e).setWidth 32) =
            if a = BitVec.ofNat 7 (32 + 8 * k + 1) then ExecCtrl.ofWord v else ExecCtrl.ofWord (e.setWidth 32) := by
          split
          · exact exec_trunc v
          · rfl
        have hs : ShiftCtrl.ofWord ((if a = BitVec.ofNat 7 (32 + 8 * k + 2) then v.extractLsb' 0 17 else s).setWidth 32) =
            if a = BitVec.ofNat 7 (32 + 8 * k + 2) then ShiftCtrl.ofWord v else ShiftCtrl.ofWord (s.setWidth 32) := by
          split
          · exact shift_trunc v
          · rfl
        have hp : PinCtrl.ofWord (if a = BitVec.ofNat 7 (32 + 8 * k + 5) then v else p) =
            if a = BitVec.ofNat 7 (32 + 8 * k + 5) then PinCtrl.ofWord v else PinCtrl.ofWord p := by split <;> rfl
        unfold cfgR cfgW; dsimp only; rw [he, hs, hp]

/-- The program words 0, 1, 2 and so on, each from its register. -/
def imemN (r : Top.Regs) : Nat → BitVec 16
  | 0 => r.imem_0
  | 1 => r.imem_1
  | 2 => r.imem_2
  | 3 => r.imem_3
  | 4 => r.imem_4
  | 5 => r.imem_5
  | 6 => r.imem_6
  | 7 => r.imem_7
  | 8 => r.imem_8
  | 9 => r.imem_9
  | 10 => r.imem_10
  | 11 => r.imem_11
  | 12 => r.imem_12
  | 13 => r.imem_13
  | 14 => r.imem_14
  | 15 => r.imem_15
  | 16 => r.imem_16
  | 17 => r.imem_17
  | 18 => r.imem_18
  | 19 => r.imem_19
  | 20 => r.imem_20
  | 21 => r.imem_21
  | 22 => r.imem_22
  | 23 => r.imem_23
  | 24 => r.imem_24
  | 25 => r.imem_25
  | 26 => r.imem_26
  | 27 => r.imem_27
  | 28 => r.imem_28
  | 29 => r.imem_29
  | 30 => r.imem_30
  | _ => r.imem_31
/-- The program as a function of the address. -/
def imemR (r : Top.Regs) (j : Fin 32) : BitVec 16 := imemN r j.val

/-- The multiplexer that fetches a program word in the netlist gives the same. -/
theorem fetch_eq (r : Top.Regs) (a : BitVec 5) : imemR r ⟨a.toNat, a.isLt⟩ =
    (if a = 0#5 then r.imem_0 else if a = 1#5 then r.imem_1 else if a = 2#5 then r.imem_2 else if a = 3#5 then r.imem_3 else if a = 4#5 then r.imem_4 else if a = 5#5 then r.imem_5 else if a = 6#5 then r.imem_6 else if a = 7#5 then r.imem_7 else if a = 8#5 then r.imem_8 else if a = 9#5 then r.imem_9 else if a = 10#5 then r.imem_10 else if a = 11#5 then r.imem_11 else if a = 12#5 then r.imem_12 else if a = 13#5 then r.imem_13 else if a = 14#5 then r.imem_14 else if a = 15#5 then r.imem_15 else if a = 16#5 then r.imem_16 else if a = 17#5 then r.imem_17 else if a = 18#5 then r.imem_18 else if a = 19#5 then r.imem_19 else if a = 20#5 then r.imem_20 else if a = 21#5 then r.imem_21 else if a = 22#5 then r.imem_22 else if a = 23#5 then r.imem_23 else if a = 24#5 then r.imem_24 else if a = 25#5 then r.imem_25 else if a = 26#5 then r.imem_26 else if a = 27#5 then r.imem_27 else if a = 28#5 then r.imem_28 else if a = 29#5 then r.imem_29 else if a = 30#5 then r.imem_30 else r.imem_31) := by
  match a with
  | ⟨⟨0, _⟩⟩ => rfl
  | ⟨⟨1, _⟩⟩ => rfl
  | ⟨⟨2, _⟩⟩ => rfl
  | ⟨⟨3, _⟩⟩ => rfl
  | ⟨⟨4, _⟩⟩ => rfl
  | ⟨⟨5, _⟩⟩ => rfl
  | ⟨⟨6, _⟩⟩ => rfl
  | ⟨⟨7, _⟩⟩ => rfl
  | ⟨⟨8, _⟩⟩ => rfl
  | ⟨⟨9, _⟩⟩ => rfl
  | ⟨⟨10, _⟩⟩ => rfl
  | ⟨⟨11, _⟩⟩ => rfl
  | ⟨⟨12, _⟩⟩ => rfl
  | ⟨⟨13, _⟩⟩ => rfl
  | ⟨⟨14, _⟩⟩ => rfl
  | ⟨⟨15, _⟩⟩ => rfl
  | ⟨⟨16, _⟩⟩ => rfl
  | ⟨⟨17, _⟩⟩ => rfl
  | ⟨⟨18, _⟩⟩ => rfl
  | ⟨⟨19, _⟩⟩ => rfl
  | ⟨⟨20, _⟩⟩ => rfl
  | ⟨⟨21, _⟩⟩ => rfl
  | ⟨⟨22, _⟩⟩ => rfl
  | ⟨⟨23, _⟩⟩ => rfl
  | ⟨⟨24, _⟩⟩ => rfl
  | ⟨⟨25, _⟩⟩ => rfl
  | ⟨⟨26, _⟩⟩ => rfl
  | ⟨⟨27, _⟩⟩ => rfl
  | ⟨⟨28, _⟩⟩ => rfl
  | ⟨⟨29, _⟩⟩ => rfl
  | ⟨⟨30, _⟩⟩ => rfl
  | ⟨⟨31, _⟩⟩ => rfl
  | ⟨⟨n + 32, h⟩⟩ => exact absurd h (by omega)

/-! ## The three machines in order -/

variable (s0 s1 s2 : SMState) (c0 c1 c2 : SMConfig) (im : Fin 32 → BitVec 16) (en : BitVec 4) (sh : Shared) (g : GpioCfg)
  (y1 y2 : BitVec 20)

/-- What a machine reads in this clock: the pins and the program. -/
def envC (im : Fin 32 → BitVec 16) (view : Word) : SMEnv := { pinsIn := view, imem := fun a => im ⟨a.toNat, a.isLt⟩ }

/-- The three machines run one after the other, each with the shared registers as the one before
left them. -/
theorem run_mk (view : Word) :
    (List.range numSM).foldl (fun st i => st.stepSM view i) (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2) =
      let r0 := clockM c0 0 (envC im view) (en.getLsbD 0) sh s0
      let r1 := clockM c1 1 (envC im view) (en.getLsbD 1) r0.2 s1
      let r2 := clockM c2 2 (envC im view) (en.getLsbD 2) r1.2 s2
      mk r0.1 r1.1 r2.1 c0 c1 c2 im en r2.2 g y1 y2 := by
  have hf : ∀ s0 s1 s2 sh, (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).imemFn = fun a => im ⟨a.toNat, a.isLt⟩ :=
    fun s0 s1 s2 sh => funext (imemFn_mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2)
  have e0 : ∀ s0 s1 s2 sh, (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).stepSM view 0 =
      mk (clockM c0 0 (envC im view) (en.getLsbD 0) sh s0).1 s1 s2 c0 c1 c2 im en
        (clockM c0 0 (envC im view) (en.getLsbD 0) sh s0).2 g y1 y2 := by
    intro s0 s1 s2 sh; rw [stepSM_def, hf]; rfl
  have e1 : ∀ s0 s1 s2 sh, (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).stepSM view 1 =
      mk s0 (clockM c1 1 (envC im view) (en.getLsbD 1) sh s1).1 s2 c0 c1 c2 im en
        (clockM c1 1 (envC im view) (en.getLsbD 1) sh s1).2 g y1 y2 := by
    intro s0 s1 s2 sh; rw [stepSM_def, hf]; rfl
  have e2 : ∀ s0 s1 s2 sh, (mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).stepSM view 2 =
      mk s0 s1 (clockM c2 2 (envC im view) (en.getLsbD 2) sh s2).1 c0 c1 c2 im en
        (clockM c2 2 (envC im view) (en.getLsbD 2) sh s2).2 g y1 y2 := by
    intro s0 s1 s2 sh; rw [stepSM_def, hf]; rfl
  show (((mk s0 s1 s2 c0 c1 c2 im en sh g y1 y2).stepSM view 0).stepSM view 1).stepSM view 2 = _
  rw [e0, e1, e2]

end Rtl.Chip
