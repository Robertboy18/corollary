import Rtl.Attr
import Rtl.Step
set_option linter.all false

/-!
# Unfolding individual spec fields

The functions of `Rtl.Spec` return records with about twenty fields, and a proof about one register
shouldn't have to look at all the others. So the commands here prove one small lemma for each
function and field, and put it into the simp set `rtl_spec`. Then `simp only [rtl_spec]` unfolds
only what a goal asks for.
-/

namespace Rtl.Spec
open Rtl.Sm Lean Elab Command Meta

/-- The names of the fields of a structure. -/
def fieldsOf (n : Name) : MetaM (Array Name) := return getStructureFields (← getEnv) n

/-- `(if c then p else q).f = if c then p.f else q.f` for every field of a structure. -/
elab "ite_proj " s:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverload s
  for f in getStructureFields (← getEnv) n do
    let proj := mkIdent (`_root_ ++ n ++ f)
    let nm := mkIdent (`_root_ ++ n ++ f.appendAfter "_ite")
    elabCommand (← `(@[rtl_spec] theorem $nm (c : Prop) [Decidable c] (p q : $s) :
      $proj (if c then p else q) = if c then $proj p else $proj q := apply_ite $proj c p q))

ite_proj Env
ite_proj R
ite_proj Ctl

/-- The first part of an `if` between two pairs is an `if` between their first parts. -/
@[rtl_spec] theorem fst_ite {α β} (c : Prop) [Decidable c] (p q : α × β) :
    (if c then p else q).1 = if c then p.1 else q.1 := apply_ite Prod.fst c p q
/-- The second part of an `if` between two pairs is an `if` between their second parts. -/
@[rtl_spec] theorem snd_ite {α β} (c : Prop) [Decidable c] (p q : α × β) :
    (if c then p else q).2 = if c then p.2 else q.2 := apply_ite Prod.snd c p q

/-- For a definition `f` with values in a structure, prove and tag `(f ..).fld = ..` for each field. -/
elab "proj_lemmas " fs:ident* : command => do
  for fid in fs do
    let f ← liftCoreM <| realizeGlobalConstNoOverload fid
    liftTermElabM do
      let info ← getConstInfo f
      forallTelescopeReducing info.type fun xs res => do
        let .const s _ := res.getAppFn | throwError "not a structure"
        let some ext ← getSimpExtension? `rtl_spec | throwError "no simp set"
        let thms ← ext.getTheorems
        let thms ← thms.addDeclToUnfold f
        let ctx ← Simp.mkContext (config := { zeta := true, zetaDelta := true }) (simpTheorems := #[thms])
          (congrTheorems := ← getSimpCongrTheorems)
        for fld in getStructureFields (← getEnv) s do
          let lhs ← mkProjection (mkAppN (mkConst f) xs) fld
          let (r, _) ← simp lhs ctx
          let stmt ← mkForallFVars xs (← mkEq lhs r.expr)
          let pf ← mkLambdaFVars xs (← r.getProof)
          let nm := f.appendAfter ("_" ++ fld.toString)
          addDecl (.thmDecl { name := nm, levelParams := [], type := ← instantiateMVars stmt,
                              value := ← instantiateMVars pf })
          addSimpTheorem ext nm true false .global 1000

proj_lemmas envOf ctlOf workOf execJmp execWait execIn execOut execPush execPull execMov execIrq execSet
proj_lemmas execOp refill applySideSet
proj_lemmas attempt commit

/-- The registers that steer the machine, after an execution cycle. -/
@[rtl_spec] theorem tick_fst (e : Env) (k : BitVec 2) (c : Ctl) (s : R) : (tick e k c s).1 =
    if c.delay != 0#5 && !c.hostExec then { c with delay := c.delay - 1#5 }
    else commit e c (attempt e k c s) := by unfold tick; split <;> rfl
/-- An execution cycle leaves the working registers alone if it's a delay cycle, and otherwise as
the attempt at the instruction leaves them. If the instruction is done, `irqSetDone` is cleared. -/
@[rtl_spec] theorem tick_snd (e : Env) (k : BitVec 2) (c : Ctl) (s : R) : (tick e k c s).2 =
    if c.delay != 0#5 && !c.hostExec then s
    else if (attempt e k c s).stalled then attempt e k c s
    else { attempt e k c s with irqSetDone := false } := by unfold tick; split <;> rfl
/-- The registers that steer the machine, after the machine's part of a clock. -/
@[rtl_spec] theorem core_fst (k : BitVec 2) (i : In) (r : Regs) : (core k i r).1 =
    if due i r then (tick (envOf i) k (ctlOf r) (workOf i r)).1 else ctlOf r := by
  unfold core; split <;> rfl
/-- In a clock in which the machine executes (`due`), its working registers become what `tick` makes
of them. In any other clock they stay as they are. -/
@[rtl_spec] theorem core_snd (k : BitVec 2) (i : In) (r : Regs) : (core k i r).2 =
    if due i r then (tick (envOf i) k (ctlOf r) (workOf i r)).2 else workOf i r := by
  unfold core; split <;> rfl

attribute [rtl_spec] thr sat32 lowMask rotl rotr writePins readPin shiftIn outBits outRest crcStep
  crcFeed irqIndex flag setFlag clearFlag outCount setCount sideCount movApply movSource
  delayBits sideEnable sideData delay sideSet word isPull refills status
  b bit hostPop due ofBool divNext
  outPinsOut outPinsDir outIrq outTxPop outRxPush outRxData outTxPush outRxPop outRxfData outInstr

end Rtl.Spec
