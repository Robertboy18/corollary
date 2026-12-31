import Corollary.Proofs.Pioasm
import RtlPins
import Wave
import Pio

/-!
Alternative proofs for AnTT (`docs/ANTT.md`).  The dump program (option `-s`) takes a theorem `Split.X` as the proof of `X`,
after it has compared the two statements.  Lean's kernel checks everything here, and nothing in the libraries uses it.
-/

/-!
`Rtl.Chip.view_eq` is a proof by `bv_decide`, and AnTT's second kernel needs more than 8 GiB for it.  Here the masks are variables, so that nothing has
to compute with them but two closed equations at the end.
-/

namespace Split.Rtl.Chip.view_eq

theorem inputs {R y y2 z : BitVec 20} (hy : y2 &&& R = y &&& R) :
    (y2 ^^^ z).setWidth 32 &&& R.setWidth 32 = (0#12 ++ (y ^^^ z)) &&& R.setWidth 32 := by
  ext i hi
  have h := congrArg (fun v : BitVec 20 => v.getLsbD i) hy
  simp only [BitVec.getLsbD_and] at h
  by_cases h20 : i < 20
  · have e : (0#12 ++ (y ^^^ z)).getLsbD i = (y ^^^ z).getLsbD i := by
      rw [BitVec.getLsbD_append]; simp [h20]
    simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_xor, e]
    cases hR : R.getLsbD i <;> simp_all
  · have hR : R.getLsbD i = false := BitVec.getLsbD_of_ge R i (by omega)
    simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hR, Bool.and_false]

theorem masks {A E D p : BitVec 32} {R q y y2 z : BitVec 20} (hA : R.setWidth 32 = A) (hD : E &&& ~~~A = D)
    (h1 : p &&& E = (0#12 ++ q) &&& E) (hy : y2 &&& R = y &&& R) :
    ((y2 ^^^ z).setWidth 32 &&& A) ||| (p &&& (E &&& ~~~A)) = ((0#12 ++ (y ^^^ z)) &&& A) ||| ((0#12 ++ q) &&& D) := by
  subst hA hD
  rw [inputs hy, ← BitVec.and_assoc, h1, BitVec.and_assoc]

end Split.Rtl.Chip.view_eq

open Rtl.Chip Corollary in
theorem Split.Rtl.Chip.view_eq (c : Regs) (sh : Shared) (y1 y2 : BitVec 20) (h : Same 0x000FFFFF#32 0x000000FF#32 sh (sharedR c.top))
    (hy : y2 &&& readable = c.top.sync2 &&& readable) : (absC c sh y1 y2).pinsView = ((0#12 ++ (c.top.sync2 ^^^ c.top.in_inv)) &&& 0x000F80FF#32) ||| ((0#12 ++ c.top.pins_out) &&& 0x00007F00#32) :=
  Split.Rtl.Chip.view_eq.masks (A := 0x000F80FF#32) (E := 0x000FFFFF#32) (R := readable) (by decide) (by decide) h.out hy

example : type_of% @Rtl.Chip.view_eq := @Split.Rtl.Chip.view_eq

/-!
The other proofs are for evaluations that compare two whole states of the chip, such as the one at the end of a load over SPI with the state that the
theorems start from, or two outputs of an assembler.  `decide` uses the test for equality that Lean derives for a structure.  After each field it casts
along an equality, and AnTT's kernels then compute the rest again: every register write makes that 3.5 times as long.  `Fast.state` and `Fast.output`
compare one field after the other.  Each theorem that is proved by one evaluation with a derived test gets the same proof with one of these.
-/

open Lean Corollary Corollary.Proofs

namespace Fast

open Elab Command in
/-- `parts S t` defines `t`, a test for equality of the structure `S` that compares one field after the other. -/
elab "parts " S:ident t:ident : command => do
  let n ← liftCoreM (realizeGlobalConstNoOverload S)
  let eq (f : Name) : CommandElabM Term := `($(mkIdent (`x ++ f)) = $(mkIdent (`y ++ f)))
  let fs := (getStructureFields (← getEnv) n).toList.reverse
  let p ← fs.tail.foldlM (fun p f => do `($(← eq f) ∧ $p)) (← eq fs.head!)
  elabCommand (← `(instance (priority := 2000) $t:ident : DecidableEq $S := fun $(mkIdent `x) $(mkIdent `y) =>
    decidable_of_iff ($p) (Iff.of_eq ($(mkIdent (n ++ `mk ++ `injEq)) ..).symm)))

parts Corollary.Fifo fifo
parts Corollary.SMState machine
parts Corollary.ExecCtrl execCtrl
parts Corollary.ShiftCtrl shiftCtrl
parts Corollary.PinCtrl pinCtrl
parts Corollary.SMConfig config
parts Corollary.Shared shared
parts Corollary.GpioCfg gpio
parts Corollary.ChipState state
parts Corollary.Proofs.Pioasm.Output output

theorem state_eq : state = instDecidableEqChipState := by funext x y; exact Subsingleton.elim _ _
theorem output_eq : output = Pioasm.instDecidableEqOutput := by funext x y; exact Subsingleton.elim _ _

/-- What stands for a constant of the libraries, and the theorem that says that it is the same. -/
abbrev Fasts := NameMap (Name × Name)

def tests : Fasts := ({} : Fasts) |>.insert ``instDecidableEqChipState (``state, ``state_eq)
  |>.insert ``Pioasm.instDecidableEqOutput (``output, ``output_eq)

def slowIn (map : Fasts) (e : Expr) : List Name := (e.getUsedConstants.filter map.contains).toList

def swap (map : Fasts) (e : Expr) : Expr :=
  e.replace fun | .const c us => (map.find? c).map fun (d, _) => .const d us | _ => none

/-- A proof of `swap map e = e`. -/
def same (map : Fasts) (e : Expr) : MetaM Expr := do
  let mut l := swap map e
  let mut r ← Meta.mkEqRefl l
  for c in slowIn map e do
    let some (d, h) := map.find? c | continue
    let turn (x : Level → Expr) := l.replace fun | .const n _ => if n == d then some (x 0) else none | _ => none
    let f ← Meta.withLocalDeclD `f (← getConstInfo c).type fun x => Meta.mkLambdaFVars #[x] (turn fun _ => x)
    r ← Meta.mkEqTrans r (← Meta.mkCongrArg f (mkConst h))
    l := turn fun _ => .const c []
  return r

/-- Whether a proof is one evaluation. -/
def evaluates : Expr → Bool
  | .lam _ _ b _ => evaluates b
  | v => v.isAppOf ``of_decide_eq_true

/-- The theorems and definitions of the libraries, and of these the definitions that reach a derived test, each after those that it uses. -/
def slow : MetaM (Array ConstantInfo × Array DefinitionVal) := do
  let env ← getEnv
  let mut all : Array ConstantInfo := #[]
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    if m == `Corollary.Proofs.Pioasm || [`Rtl, `RtlPins, `Wave, `Pio].contains m.getRoot then all := all ++ d.constants
  let start : NameSet := tests.foldl (fun s c _ => s.insert c) {}
  let mut found := start
  let mut order : Array DefinitionVal := #[]
  let mut more := true
  while more do
    more := false
    for c in all do
      if let .defnInfo i := c then
        if !found.contains i.name && i.value.getUsedConstants.any found.contains then
          found := found.insert i.name; order := order.push i; more := true
  let mut sorted : Array DefinitionVal := #[]
  let mut done := start
  while sorted.size < order.size do
    for i in order do
      if !done.contains i.name && i.value.getUsedConstants.all fun c => !found.contains c || done.contains c then
        sorted := sorted.push i; done := done.insert i.name
  return (all, sorted)

run_meta do
  let (all, defs) ← slow
  let mut map := tests
  for i in defs do
    let f := `Fast ++ i.name
    addDecl (.defnDecl { i with name := f, value := swap map i.value })
    addDecl (.thmDecl { name := f ++ `same, levelParams := [], type := ← Meta.mkEq (mkConst f) (mkConst i.name), value := ← same map i.value })
    map := map.insert i.name (f, f ++ `same)
  let mut names : Array Name := #[]
  for c in all do
    if let .thmInfo i := c then
      if !(slowIn map i.value).isEmpty && evaluates i.value then
        let v := swap map i.value
        addDecl (.thmDecl { i with name := `Split ++ i.name, value := ← if (slowIn map i.type).isEmpty then pure v else do Meta.mkEqMP (← same map i.type) v })
        names := names.push i.name
  logInfo m!"{names.size} evaluations: {names}"

end Fast
