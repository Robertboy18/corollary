import Corollary.Asm

/-!
# Which programs does the assembler reject?

An assembler that quietly cuts a number down to the bits it has room for gives you a program that
does something else. Ours is meant to say no instead. These are three small checks of that. Operands
outside their range are refused, the largest ones that fit are accepted, and bad labels, delays and
side-set values are refused too. They are examples and not a proof about every bad program.
-/

namespace Corollary.Asm

/-- A program of one statement, to try an operand on. -/
private def single (stmt : Stmt) : Program := { name := "operand", lines := [{ stmt }] }

/-- Operands that don't fit their field are refused: shifting 0 or 33 bits, `set x, 32`, GPIO 32,
interrupt flag 8. -/
theorem rejects_bad_operands :
    ([.in_ .pins 0, .in_ .pins 33, .out .pins 64, .set .x 32,
      .wait true .gpio 32, .irq false false 8 false].all
      fun stmt => !(assemble (single stmt)).toBool) = true := by decide

/-- The smallest and largest values that do fit are accepted. -/
theorem accepts_operand_bounds :
    ([.in_ .pins 1, .in_ .pins 32, .out .pins 32, .set .x 31,
      .wait true .gpio 31, .irq false false 7 true].all
      fun stmt => (assemble (single stmt)).toBool) = true := by decide

/-- The assembler also refuses a wrap label that doesn't exist, the same label twice, side-set bits
and an enable bit that leave no room in the field, a delay of 32, and a side-set value that needs
more bits than there are. -/
theorem rejects_bad_directives :
    ([{ (single .nop) with wrap := some "missing" },
      { (single .nop) with lines := [{ label := some "dup", stmt := .nop },
                                     { label := some "dup", stmt := .nop }] },
      { (single .nop) with sidesetCount := 5, sidesetOpt := true },
      { (single .nop) with lines := [{ stmt := .nop, delay := 32 }] },
      { (single .nop) with sidesetCount := 1, lines := [{ stmt := .nop, side := some 2 }] }].all
      fun p => !(assemble p).toBool) = true := by decide

end Corollary.Asm
