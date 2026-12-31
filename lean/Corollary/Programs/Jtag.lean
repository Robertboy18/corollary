import Corollary.Programs

/-!
# JTAG programs

JTAG is the port that you test and debug chips through. It has a clock (TCK), a line that steers the
target's state machine (TMS), and one data line in each direction (TDI into the target, TDO out of
it).

The program here is the shifter below all of that: in each clock it sends one bit on TMS and one on
TDI and takes one from TDO. What the bits mean is the host's business.
-/

namespace Corollary.Programs

open Corollary.Asm

/-! ## The shifter

TCK is the side-set pin, TDI and TMS are the two `out` pins, and TDO is sampled while TCK is high.
The host packs eight pairs (TMS, TDI) into the top 16 bits of a FIFO word, the first pair at the
top, and gets eight bits of TDO back, right justified. -/

/-- TCK, `uo_out[1]`. -/
def jtagTck : Nat := 8
/-- TDI, `uo_out[2]`. -/
def jtagTdi : Nat := 9
/-- TMS, `uo_out[3]`. -/
def jtagTms : Nat := 10
/-- TDO, `ui_in[5]`. -/
def jtagTdo : Nat := 17
/-- The machine that the shifter runs on in the scenarios and proofs. -/
def jtagSm : Nat := 0

/-- Two instructions per clock of TCK: TDI and TMS change while it is low, and TDO is sampled while
it is high. -/
def jtagProgram : Program :=
  { name := "jtag", sidesetCount := 1
    lines :=
      [ { stmt := .out .pins 2, side := some 0, delay := 1 }
      , { stmt := .in_ .pins 1, side := some 1, delay := 1 } ] }

/-- The shifter, with TCK at the core clock over `4 * div`. -/
def jtag (div : Nat) : Firmware :=
  { program := jtagProgram
    config := withWrap jtagProgram
      { clkdiv := BitVec.ofNat 16 div
        shift := { outShiftRight := false, inShiftRight := false
                   autopull := true, autopush := true
                   pullThresh := 16, pushThresh := 8 }
        pins := { outBase := BitVec.ofNat 5 jtagTdi, outCount := 2
                  inBase := BitVec.ofNat 5 jtagTdo
                  sidesetBase := BitVec.ofNat 5 jtagTck, sidesetCount := 1
                  setBase := BitVec.ofNat 5 jtagTck, setCount := 3 } }
    -- TCK, TDI and TMS low. These pins are outputs anyway, so the directions change nothing.
    init := [ .set .pins 0, .set .pindirs 7 ]
    pins := [("tck", jtagTck), ("tdi", jtagTdi), ("tms", jtagTms), ("tdo", jtagTdo)] }

/-- Eight pairs of TMS and TDI as a FIFO word. In each pair TMS is the higher bit. -/
def jtagWord (tms tdi : BitVec 8) : Word :=
  let pairs := (List.range 8).foldl (fun acc i =>
    let k := 7 - i
    acc * 4 + (if tms.getLsbD k then 2 else 0) + (if tdi.getLsbD k then 1 else 0)) 0
  BitVec.ofNat 32 (pairs <<< 16)

/-- The shifter assembles. -/
theorem jtag_assembles : (jtag 1).assembles = true := by decide

/-- The JTAG firmware that `corollary emit` writes. -/
def jtagAll : List (String × Firmware) := [("jtag", jtag 1)]

end Corollary.Programs
