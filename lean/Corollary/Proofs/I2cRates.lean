import Corollary.Proofs.I2c

/-!
# Standard I2C rates

The write and read theorems of `Corollary.Proofs.I2c` again, for the program from the pico-examples
at the dividers that give the usual I2C rates. They are in a file of their own because the slow ones
take about a minute each to check.

The program takes 32 execution cycles for one period of SCL. With a 25 MHz clock that makes 390.6
kHz at divider 2, 260.4 kHz at divider 3 and 97.7 kHz at divider 8. The theorems also give the
shortest time that SCL is low and the shortest that it's high between START and STOP:

* Divider 8: 120 and 128 clocks, 4.8 and 5.12 us. Standard mode asks for 4.7 us low and 4.0 us high,
  so this is fine.
* Divider 3: 45 and 48 clocks, 1.8 and 1.92 us. Fast mode asks for 1.3 us low and 0.6 us high, so
  this is fine too, and it's the fastest that this program can do fast mode at 25 MHz.
* Divider 2: 30 and 32 clocks, 1.2 and 1.28 us. The high time is enough for fast mode, but the low
  time is a little short of 1.3 us: the shortest low phase is 15 execution cycles, from the
  acknowledge bit to the first bit of the next byte. `i2c_fast` is the program for this rate
  (`Corollary.Proofs.I2cFast`).

The START and STOP times at these rates are in `Corollary.Proofs.I2cTiming`.
-/

namespace Corollary.Proofs

open Programs

-- the kernel evaluates the runs, and the elaborator must not try to
attribute [local irreducible] runFeed ChipState.step ChipState.hostWrite
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- one evaluation at a time, so that their memory does not add up
set_option Elab.async false

/-- 390.6 kHz: every byte written arrives and is acknowledged. SCL is low for at least 30 clocks and
high for at least 32. -/
theorem i2c_write_delivers_div2 :
    ∀ data : BitVec 8, i2cWriteRunAt picoI2c 2 data = ([0x84, data.toNat], 0, 30, 32) :=
  i2cWriteRunAt_of_check (by decide) (by decide +kernel) (by decide +kernel)

/-- 390.6 kHz: every byte that the target holds is read back. -/
theorem i2c_read_receives_div2 :
    ∀ v : BitVec 8, i2cReadRunAt picoI2c 2 v = ([0x85, v.setWidth 32], 0, 30, 32) :=
  i2cReadRunAt_of_check (by decide) (by decide +kernel) (by decide +kernel)

/-- 260.4 kHz, fast mode: every byte written arrives and is acknowledged. SCL is low for at least 45
clocks (1.8 us) and high for at least 48. -/
theorem i2c_write_delivers_div3 :
    ∀ data : BitVec 8, i2cWriteRunAt picoI2c 3 data = ([0x84, data.toNat], 0, 45, 48) :=
  i2cWriteRunAt_of_check (by decide) (by decide +kernel) (by decide +kernel)

/-- 260.4 kHz, fast mode: every byte that the target holds is read back. -/
theorem i2c_read_receives_div3 :
    ∀ v : BitVec 8, i2cReadRunAt picoI2c 3 v = ([0x85, v.setWidth 32], 0, 45, 48) :=
  i2cReadRunAt_of_check (by decide) (by decide +kernel) (by decide +kernel)

/-- 97.7 kHz: every byte written arrives and is acknowledged. SCL is low for at least 120 clocks and
high for at least 128. -/
theorem i2c_write_delivers_div8 :
    ∀ data : BitVec 8, i2cWriteRunAt picoI2c 8 data = ([0x84, data.toNat], 0, 120, 128) :=
  i2cWriteRunAt_of_check (by decide) (by decide +kernel) (by decide +kernel)

/-- 97.7 kHz: every byte that the target holds is read back. -/
theorem i2c_read_receives_div8 :
    ∀ v : BitVec 8, i2cReadRunAt picoI2c 8 v = ([0x85, v.setWidth 32], 0, 120, 128) :=
  i2cReadRunAt_of_check (by decide) (by decide +kernel) (by decide +kernel)

end Corollary.Proofs
