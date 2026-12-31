import Lean

/-!
# Two sets of simp lemmas

`simp` is Lean's tactic for rewriting. The proofs about the Verilog use it with two sets of lemmas
of their own, and Lean wants the name of a set declared in an earlier file than the one that adds to
it. That's all that is here.
-/

/-- The nets of a translated Verilog module, so what each signal inside it is. -/
register_simp_attr rtl_net
/-- The definitions of `Rtl.Spec`, the state machine on bit vectors. -/
register_simp_attr rtl_spec
