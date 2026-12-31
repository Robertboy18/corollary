import Corollary.Scenario

/-!
# Regression tests for edge cases

Each of these is a corner of the RP2040's behaviour that is easy to get wrong, cut down to a few
register writes: a program memory address outside the memory, reading an output pin, `status` when
autopull takes a word in the same cycle, delays on `mov exec` and `out exec`, side-set and FIFO
flags of instructions that the host executes, and a push and a pop of a full FIFO in the same clock.
The model says what is right, and the Verilog has to agree. `Corollary.Proofs.Regression` states
some of them as theorems.
-/

namespace Corollary

/-- A scenario with nothing connected: just these host actions, from reset. -/
private def regression (name : String) (acts : List HostAct) : Scenario :=
  let (ops, t) := schedule 400 acts
  { name, cycles := t + hostGap, host := ops, env := .stimulus [(0, 0)] }

/-- The regression tests. Their names say what each is about. -/
def regressionScenarios : List Scenario :=
  [ regression "regression_alias_imem"
      [.w 0x60 0xE027, .r (Reg.smInstr 0)],
    regression "regression_gpio_output_read"
      [.w (Reg.smPinCtrl 0) ({setBase := 8, setCount := 1} : PinCtrl).toWord,
       .w (Reg.smInstr 0) (Reg.instrWord (.set .pins 1)), .r Reg.gpioIn,
       .w Reg.gpioOutInv 0x100, .r Reg.gpioIn,
       .w Reg.gpioInInv 0x100, .r Reg.gpioIn,
       .w (Reg.smInstr 0) (Reg.instrWord (.mov .isr .none .pins)),
       .w (Reg.smInstr 0) (Reg.instrWord (.push false false 0)), .r (Reg.rxf 0)],
    regression "regression_status_autopull"
      [.w (Reg.smShiftCtrl 0) ({autopull := true} : ShiftCtrl).toWord,
       .w (Reg.smExecCtrl 0) ({statusN := 1} : ExecCtrl).toWord,
       .w (Reg.txf 0) 0x1234,
       .w (Reg.smInstr 0) (Reg.instrWord (.mov .isr .none .status)),
       .w (Reg.smInstr 0) (Reg.instrWord (.push false false 0)), .r (Reg.rxf 0)],
    regression "regression_exec_delay"
      [.w (Reg.smPinCtrl 0) ({setCount := 1} : PinCtrl).toWord,
       .w (Reg.smShiftCtrl 0) ({outShiftRight := false} : ShiftCtrl).toWord,
       .w (Reg.txf 0) 0xE001,
       .w (Reg.smInstr 0) (Reg.instrWord (.pull false true 0)),
       .w (Reg.smInstr 0) (Reg.instrWord (.mov .x .none .osr)),
       .w (Reg.txf 0) 0xE0000000,
       .w (Reg.smInstr 0) (Reg.instrWord (.pull false true 0)),
       .w (Reg.imem 0) ((encode {ds := 31, op := .mov .exec .none .x}).setWidth 32),
       .w (Reg.imem 1) ((encode {ds := 31, op := .out .exec 16}).setWidth 32),
       .w (Reg.imem 2) (Reg.instrWord (.jmp .always 2)),
       .w Reg.ctrl 1],
    regression "regression_sideset_fifo_flags"
      [.w (Reg.smPinCtrl 0) ({setCount := 1, sidesetCount := 1} : PinCtrl).toWord,
       .w (Reg.smInstr 0) (Reg.instrWord (.set .pins 1)), .r Reg.gpioOut,
       .w (Reg.smShiftCtrl 0) ({autopull := true} : ShiftCtrl).toWord,
       .w (Reg.txf 0) 0xA,
       .w (Reg.smInstr 0) (Reg.instrWord (.pull false true 0)),
       .w (Reg.txf 0) 0xB,
       .w (Reg.smInstr 0) (Reg.instrWord (.pull false true 0)), .r Reg.flevel,
       .w (Reg.smInstr 0) (Reg.instrWord (.mov .isr .none .osr)),
       .w (Reg.smInstr 0) (Reg.instrWord (.push false false 0)), .r (Reg.rxf 0),
       .w (Reg.smInstr 0) (Reg.instrWord (.out .null 0)),
       .w (Reg.smInstr 0) (Reg.instrWord (.out .null 0)),
       .w (Reg.smInstr 0) (Reg.instrWord (.out .null 1)), .r Reg.fdebug,
       .w Reg.ctrl 0x10,
       .w (Reg.smShiftCtrl 0) ({autopush := true, pushThresh := 1} : ShiftCtrl).toWord,
       .w (Reg.smInstr 0) (Reg.instrWord (.in_ .null 1)),
       .w (Reg.smInstr 0) (Reg.instrWord (.in_ .null 1)),
       .w (Reg.smInstr 0) (Reg.instrWord (.in_ .null 1)),
       .w (Reg.smInstr 0) (Reg.instrWord (.in_ .null 1)),
       .w (Reg.smInstr 0) (Reg.instrWord (.in_ .null 1)), .r Reg.fdebug],
    let (ops, t) := schedule 400
      [.w (Reg.imem 0) (Reg.instrWord (.jmp .always 1)),
       .w (Reg.imem 1) (Reg.instrWord (.pull false true 0)),
       .w (Reg.imem 2) (Reg.instrWord (.jmp .always 2)),
       .w (Reg.smClkdiv 0) 1000,
       .w (Reg.txf 0) 1, .w (Reg.txf 0) 2, .w (Reg.txf 0) 3, .w (Reg.txf 0) 4]
    let (tail, last) := schedule (t + 1341) [.r Reg.flevel, .r Reg.fdebug]
    {name := "regression_full_tx_push_pop", cycles := last + hostGap,
     host := ops ++ [(t, .write Reg.ctrl 1), (t + 1001, .write (Reg.txf 0) 5)] ++ tail,
     env := .stimulus [(0, 0)]}
  ]

end Corollary
