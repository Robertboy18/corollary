import Lean
import Std.Tactic.BVDecide.Reflect

/-!
`lean --run theorems.lean OUT MODULE…` lists each reachable Corollary theorem with the library, the module, the name, `written` or `generated`, the number of axioms that
`bv_decide` left behind it, and the number of others beyond the three of Lean's logic.  What counts as
written, and that a generated theorem counts in each module that has it, is as in `Corollary/Axioms/Check.lean`.
-/

open Lean

def libraries : List Name := [`Corollary, `KernelProofs, `Rtl, `RtlPins, `Wave, `Pio, `Draw]

def standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- `type` is `verifyBVExpr e c = true`, the statement of an axiom that `bv_decide` adds. -/
def isCertificate (type : Expr) : Bool :=
  type.isAppOfArity ``Eq 3 && type.appArg!.isConstOf ``Bool.true &&
    type.appFn!.appArg!.isAppOfArity ``Std.Tactic.BVDecide.Reflect.verifyBVExpr 2

/-- The constants that `c` names in its type and its value. -/
def names (c : ConstantInfo) : Array Name := Id.run do
  let mut s : NameSet := {}
  for n in c.type.getUsedConstants do s := s.insert n
  if let some v := c.value? (allowOpaque := true) then for n in v.getUsedConstants do s := s.insert n
  if let .inductInfo i := c then for n in i.ctors do s := s.insert n
  return s.toList.toArray

/-- For each constant that the roots reach, the axioms behind it: a set of bits, by place in the array. -/
partial def reach (env : Environment) (roots : Array Name) : IO (Std.HashMap Name Nat × Array Name) := do
  let mut done : Std.HashMap Name Nat := {}
  let mut axioms : Array Name := #[]
  for r in roots do
    if done.contains r then continue
    let mut stack : Array (Name × Array Name × Nat × Nat) := #[(r, (env.find? r).elim #[] names, 0, 0)]
    done := done.insert r 0
    while h : stack.size > 0 do
      let (n, uses, k, bits) := stack[stack.size - 1]
      stack := stack.pop
      if h : k < uses.size then
        match done[uses[k]]? with
        | some b => stack := stack.push (n, uses, k + 1, bits ||| b)
        | none =>
          let some c := env.find? uses[k] | throw (IO.userError s!"unknown constant {uses[k]}")
          if let .axiomInfo _ := c then axioms := axioms.push c.name
          done := done.insert c.name 0
          stack := (stack.push (n, uses, k, bits)).push (c.name, names c, 0, 0)
      else
        let own := match axioms.idxOf? n with | some i => 1 <<< i | none => 0
        done := done.insert n (bits ||| own)
  return (done, axioms)

def count (bits : Nat) (axioms : Array Name) (p : Name → Bool) : Nat :=
  (List.range axioms.size).countP fun i => bits.testBit i && p axioms[i]!

unsafe def main (args : List String) : IO Unit := do
  let out :: modules := args | throw (IO.userError "usage: theorems.lean OUT MODULE…")
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (modules.toArray.map fun m => { module := m.toName }) {} (loadExts := true)
  let mut thms : Array (Name × Name) := #[]
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    if libraries.contains m.getRoot then
      for c in d.constants do if let .thmInfo _ := c then thms := thms.push (m, c.name)
  let (sets, axioms) ← reach env (thms.map (·.2))
  let certificate (a : Name) := (env.find? a).any (isCertificate ·.type)
  let file ← IO.FS.Handle.mk out .write
  for (m, n) in thms do
    let (r, _) ← (findDeclarationRanges? n : CoreM _).toIO { fileName := "", fileMap := default } { env }
    let written := !env.isProjectionFn n && r.any fun r => r.selectionRange.pos != r.range.pos
    let bits := sets[n]!
    file.putStrLn ("\t".intercalate [m.getRoot.toString, m.toString, n.toString, if written then "written" else "generated",
      toString (count bits axioms certificate), toString (count bits axioms fun a => !certificate a && !standard.contains a)])
