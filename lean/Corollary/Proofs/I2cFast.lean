import Corollary.Proofs.I2c

/-!
# Measuring fast-mode I2C timing

Fast mode is I2C at up to 400 kHz. The rate alone isn't enough: the specification also says how long
SCL has to be low and high, how long a START has to stand, and so on. So these theorems don't only
say that the bytes arrive, they also give the shortest case of every bus time.

The program is `i2c_fast` (`Corollary.Programs.I2c`) on the pins of the Tiny Tapeout I2C Pmod, SCL
on GPIO 2 and SDA on GPIO 3, against the target model. The statements are those of
`Corollary.Proofs.I2c` for this controller. A clock is 40 ns at 25 MHz.

At divider 2, 390.6 kHz, with one table entry for each level of START and STOP and two entries of
free bus after a STOP (`fastI2c`):

* `i2c_fast_write_delivers_div2`, `i2c_fast_read_receives_div2`: every byte is written and read. SCL
  is low for at least 36 clocks, 1.44 us, and high for at least 28, 1.12 us.
* `i2c_fast_timing_div2`: over two transfers back to back with a repeated START, the START hold,
  START setup and STOP setup times are 20 clocks, 0.8 us, the bus is free for 48, 1.92 us, and data
  is set up 16 before the clock, 0.64 us.

Fast mode asks for 1.3 us low, 0.6 us high, 0.6 us START hold, START setup and STOP setup, 1.3 us
bus free and 100 ns data setup, so all of them are met. With one entry of free bus after a STOP, as
the pico-examples have it, the bus would be free for only 28 clocks, 1.12 us, when the host is as
fast as it can be. That's why `fastI2c` sends two.

At divider 8, 97.7 kHz, with two table entries for each level (`slowI2c`):

* `i2c_fast_timing_div8`: 5.76 us low, 4.48 us high, 6.4 us START hold, START setup and STOP setup,
  7.68 us bus free, 2.56 us data setup. Standard mode asks for 4.7, 4.0, 4.0, 4.7, 4.0 and 4.7 us
  and 250 ns, so all of them are met.

Each theorem is one transfer or pair of transfers from reset for each value of the byte, against a
target that never holds the clock low, with a host that pushes as fast as the FIFO takes words.
Lean's kernel runs the packed chip model. The model has no rise times: on a real bus they take up to
300 ns of each high time.
-/

namespace Corollary.Proofs

open Programs

-- the kernel evaluates the runs, and the elaborator must not try to
attribute [local irreducible] runFeed ChipState.step ChipState.hostWrite
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- one evaluation at a time, so that their memory does not add up
set_option Elab.async false

/-- `i2c_fast` for standard mode, with every level of START and STOP held for two table entries. -/
def slowI2c : I2cMaster := { fastI2c with rep := 2 }

/-- 390.6 kHz: every byte written arrives and is acknowledged. SCL is low for at least 36 clocks and
high for at least 28. -/
theorem i2c_fast_write_delivers_div2 :
    ∀ data : BitVec 8, i2cWriteRunAt fastI2c 2 data = ([0x84, data.toNat], 0, 36, 28) :=
  i2cWriteRunAt_of_check (by decide) (by decide +kernel) (by decide +kernel)

/-- 390.6 kHz: every byte that the target holds is read back. -/
theorem i2c_fast_read_receives_div2 :
    ∀ v : BitVec 8, i2cReadRunAt fastI2c 2 v = ([0x85, v.setWidth 32], 0, 36, 28) :=
  i2cReadRunAt_of_check (by decide) (by decide +kernel) (by decide +kernel)

/-- 390.6 kHz: every bus time is what fast mode asks for or longer, for every byte read and written. -/
theorem i2c_fast_timing_div2 :
    ∀ v : BitVec 8, i2cTimingRunAt fastI2c 2 v =
      i2cTimingExpected v ⟨36, 28, 20, 20, 20, 48, 16⟩ :=
  Lanes.forall_byte
    (i2cTimingRunAt_of_check (w := 6) (by decide) (by decide +kernel) (fun b => 0#2 ++ b) (by decide +kernel))
    (i2cTimingRunAt_of_check (w := 6) (by decide) (by decide +kernel) (fun b => 1#2 ++ b) (by decide +kernel))
    (i2cTimingRunAt_of_check (w := 6) (by decide) (by decide +kernel) (fun b => 2#2 ++ b) (by decide +kernel))
    (i2cTimingRunAt_of_check (w := 6) (by decide) (by decide +kernel) (fun b => 3#2 ++ b) (by decide +kernel))

/-- 97.7 kHz: every bus time is what standard mode asks for or longer, for every byte read and
written. -/
theorem i2c_fast_timing_div8 :
    ∀ v : BitVec 8, i2cTimingRunAt slowI2c 8 v =
      i2cTimingExpected v ⟨144, 112, 160, 160, 160, 192, 64⟩ :=
  Lanes.forall_byte
    (i2cTimingRunAt_of_check (w := 6) (by decide) (by decide +kernel) (fun b => 0#2 ++ b) (by decide +kernel))
    (i2cTimingRunAt_of_check (w := 6) (by decide) (by decide +kernel) (fun b => 1#2 ++ b) (by decide +kernel))
    (i2cTimingRunAt_of_check (w := 6) (by decide) (by decide +kernel) (fun b => 2#2 ++ b) (by decide +kernel))
    (i2cTimingRunAt_of_check (w := 6) (by decide) (by decide +kernel) (fun b => 3#2 ++ b) (by decide +kernel))

end Corollary.Proofs
