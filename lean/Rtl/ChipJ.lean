import Rtl.ChipI
set_option linter.all false

/-!
# SPI bit timing

A host talks to the chip over SPI in frames of 40 bits: a write flag, seven bits of address, 32 bits
of data. This file says what the SPI port in the Verilog does in one clock. If it's selected and SCK
has just risen, it takes one bit. Otherwise it takes nothing. `View` is the part of its registers
that decides what it asks the chip to do. `Rtl.ChipK` puts 40 bits together to one register write.
-/

namespace Rtl.Chip
open Corollary

/-- The part of the SPI port's registers that decides what it asks for: how many bits have come, the
bits themselves, whether it's a write, the address and the data. -/
structure View where
  cnt : BitVec 6
  sh : BitVec 31
  isw : BitVec 1
  addr : BitVec 7
  wdata : BitVec 32

/-- The `View` of the registers `r`. -/
def viewOf (r : Spi.Regs) : View := ⟨r.bit_cnt, r.shift_in, r.is_write, r.addr, r.wdata⟩

/-- The view after one more bit, `b`, has come in. -/
def View.bit (v : View) (b : BitVec 1) : View :=
  { cnt := v.cnt + 1#6, sh := v.sh.extractLsb' 0 30 ++ b
    isw := if v.cnt = 7#6 then v.sh.extractLsb' 6 1 else v.isw
    addr := if v.cnt = 7#6 then v.sh.extractLsb' 0 6 ++ b else v.addr
    wdata := if v.cnt = 39#6 ∧ v.isw = 1#1 then v.sh ++ b else v.wdata }
/-- The read strobe after one more bit. It comes with the eighth bit, if the frame is a read. -/
def View.rd (v : View) : BitVec 1 := if v.cnt = 7#6 then ~~~(v.sh.extractLsb' 6 1) else 0#1
/-- The write strobe after one more bit. It comes with the fortieth bit, if the frame is a write. -/
def View.wr (v : View) : BitVec 1 := if v.cnt = 39#6 ∧ v.isw = 1#1 then 1#1 else 0#1

/-- Two views are equal if their five parts are. -/
theorem view_ext {p q : View} (h1 : p.cnt = q.cnt) (h2 : p.sh = q.sh) (h3 : p.isw = q.isw) (h4 : p.addr = q.addr)
    (h5 : p.wdata = q.wdata) : p = q := by cases p; cases q; simp_all

variable (i : Spi.In) (r : Spi.Regs)

/-- SCK, MOSI and CS_n each go through two registers, the synchronizer. SCK goes through one more,
so that the port can see an edge. -/
theorem spi_sync : (Spi.next i r).sck_s = r.sck_s.extractLsb' 0 1 ++ i.sck ∧ (Spi.next i r).sck_d = r.sck_s.extractLsb' 1 1 ∧
    (Spi.next i r).mosi_s = r.mosi_s.extractLsb' 0 1 ++ i.mosi ∧ (Spi.next i r).cs_s = r.cs_s.extractLsb' 0 1 ++ i.cs_n :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Selected, and SCK hasn't just risen: nothing is received. -/
theorem spi_hold (hc : r.cs_s.extractLsb' 1 1 = 0#1) (hr : r.sck_s.extractLsb' 1 1 = 0#1 ∨ r.sck_d = 1#1) :
    viewOf (Spi.next i r) = viewOf r ∧ (Spi.next i r).rd_strobe = 0#1 ∧ (Spi.next i r).wr_strobe = 0#1 := by
  refine ⟨?_, ?_, ?_⟩
  · apply view_ext <;> simp only [viewOf, rtl_net] <;> bv_decide
  · simp only [rtl_net]; bv_decide
  · simp only [rtl_net]; bv_decide

/-- Selected, and SCK has just risen: one bit. -/
theorem spi_rise (hc : r.cs_s.extractLsb' 1 1 = 0#1) (hr : r.sck_s.extractLsb' 1 1 = 1#1) (hd : r.sck_d = 0#1) :
    viewOf (Spi.next i r) = (viewOf r).bit (r.mosi_s.extractLsb' 1 1) ∧ (Spi.next i r).rd_strobe = (viewOf r).rd ∧
      (Spi.next i r).wr_strobe = (viewOf r).wr := by
  refine ⟨?_, ?_, ?_⟩
  · apply view_ext <;> simp only [viewOf, View.bit, rtl_net] <;> bv_decide
  · simp only [viewOf, View.rd, rtl_net]; bv_decide
  · simp only [viewOf, View.wr, rtl_net]; bv_decide

/-- Not selected: the count starts over. -/
theorem spi_off (hc : r.cs_s.extractLsb' 1 1 = 1#1) :
    viewOf (Spi.next i r) = { viewOf r with cnt := 0#6 } ∧ (Spi.next i r).rd_strobe = 0#1 ∧ (Spi.next i r).wr_strobe = 0#1 := by
  refine ⟨?_, ?_, ?_⟩
  · apply view_ext <;> simp only [viewOf, rtl_net] <;> bv_decide
  · simp only [rtl_net]; bv_decide
  · simp only [rtl_net]; bv_decide

end Rtl.Chip
