import Corollary.Proofs.I2c

/-!
# Measuring the pico-examples I2C program

`Corollary.Proofs.I2cRates` gives the low and high time of SCL. This file has the rest of what the
I2C specification asks for: how long a START and a STOP stand, how long the bus is free between
transfers, how early the data is there. The run is `i2cTimingRunAt` (two transfers back to back with
a repeated START, see `Corollary.Proofs.I2c`), and the numbers are the shortest case of each time in
clocks of 40 ns. The host is as fast as it can be, so the bus free time is the worst case.

* `i2c_timing_div3`, 260.4 kHz, every byte: all times are long enough for fast mode (1.3 us low, 0.6
  us high, 0.6 us START hold, START setup and STOP setup, 1.3 us bus free, 100 ns data setup).
* `i2c_timing_div8_short`, 97.7 kHz, one example: with one table entry for each level on the bus, as
  the C driver of the pico-examples and `host/corollary_host.py` send them, START hold, START setup
  and STOP setup are 80 clocks, 3.2 us, and the bus is free for 4.48 us. Standard mode asks for 4.0,
  4.7, 4.0 and 4.7 us, so these are too short. SCL low and high are fine.
* `i2c_timing_div8`, 97.7 kHz, every byte: with every level of START and STOP held for two table
  entries (`slowPicoI2c`) all times are long enough for standard mode.

Lean's kernel runs the chip model for every value of the byte, in four evaluations of 64 bytes,
which keeps the memory of each one small.
-/

namespace Corollary.Proofs

open Programs

-- the kernel evaluates the runs, and the elaborator must not try to
attribute [local irreducible] runFeed ChipState.step ChipState.hostWrite
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- one evaluation at a time, so that their memory does not add up
set_option Elab.async false

/-- 260.4 kHz, fast mode: 1.8 us low, 1.92 us high, 1.2 us START hold, START setup and STOP setup,
1.68 us bus free, 0.96 us data setup. -/
theorem i2c_timing_div3 :
    ∀ v : BitVec 8, i2cTimingRunAt picoI2c 3 v =
      i2cTimingExpected v ⟨45, 48, 30, 30, 30, 42, 24⟩ :=
  Lanes.forall_byte
    (i2cTimingRunAt_of_check (w := 6) (by decide) (by decide +kernel) (fun b => 0#2 ++ b) (by decide +kernel))
    (i2cTimingRunAt_of_check (w := 6) (by decide) (by decide +kernel) (fun b => 1#2 ++ b) (by decide +kernel))
    (i2cTimingRunAt_of_check (w := 6) (by decide) (by decide +kernel) (fun b => 2#2 ++ b) (by decide +kernel))
    (i2cTimingRunAt_of_check (w := 6) (by decide) (by decide +kernel) (fun b => 3#2 ++ b) (by decide +kernel))

/-- 97.7 kHz with one table entry for each level. The bytes arrive, but START hold, START setup and
STOP setup are 3.2 us and the bus is free for 4.48 us, which is too short for standard mode. -/
theorem i2c_timing_div8_short :
    i2cTimingRunAt picoI2c 8 0xA7 = i2cTimingExpected 0xA7 ⟨120, 128, 80, 80, 80, 112, 64⟩ :=
  i2cTimingRunAt_of_check (w := 0) (by decide) (by decide +kernel) (fun _ => 0xA7) (by decide +kernel) 0

/-- The program from the pico-examples with every level of START and STOP held for two table
entries. -/
def slowPicoI2c : I2cMaster := { picoI2c with rep := 2, free := 2 }

/-- 97.7 kHz, standard mode, two table entries for each level: 4.8 us low, 5.12 us high, 6.4 us
START hold, START setup and STOP setup, 7.68 us bus free, 2.56 us data setup. -/
theorem i2c_timing_div8 :
    ∀ v : BitVec 8, i2cTimingRunAt slowPicoI2c 8 v =
      i2cTimingExpected v ⟨120, 128, 160, 160, 160, 192, 64⟩ :=
  Lanes.forall_byte
    (i2cTimingRunAt_of_check (w := 6) (by decide) (by decide +kernel) (fun b => 0#2 ++ b) (by decide +kernel))
    (i2cTimingRunAt_of_check (w := 6) (by decide) (by decide +kernel) (fun b => 1#2 ++ b) (by decide +kernel))
    (i2cTimingRunAt_of_check (w := 6) (by decide) (by decide +kernel) (fun b => 2#2 ++ b) (by decide +kernel))
    (i2cTimingRunAt_of_check (w := 6) (by decide) (by decide +kernel) (fun b => 3#2 ++ b) (by decide +kernel))

end Corollary.Proofs
