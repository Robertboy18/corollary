import Corollary.Lanes.Trace

/-!
# Which pins does the chip drive?

`pinTrace` gives the internal output level even when the driver is off. `pinDrive` returns `none`
when the chip releases the pin. Use it for pin proofs, especially on shared wires like I2C.
-/

namespace Corollary.Proofs

/-- What the chip does to virtual GPIO `pin`: the level it drives, or `none` while it leaves the pin
alone. GPIO 0 to 7 are the `uio` pins, which can be let go of. GPIO 8 to 14 are `uo_out[7:1]`, which
are always driven. -/
def pinDrive (pin : Nat) (o : ChipOut) : Option Bool :=
  if pin < 8 then (if o.uioOe.getLsbD pin then some (o.uioOut.getLsbD pin) else none) else some (o.uoOut.getLsbD (pin - 8))

/-- If a pin is driven in every cycle, then its trace is the driven levels. -/
theorem pinTrace_of_pinDrive {pin : Nat} : ∀ {outs : List ChipOut} {l : List Bool}, outs.map (pinDrive pin) = l.map some →
    pinTrace outs pin = l
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | o :: outs, x :: l, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      have ih := pinTrace_of_pinDrive (pin := pin) h.2
      simp only [pinTrace, List.map_cons, List.cons.injEq] at ih ⊢
      refine ⟨?_, ih⟩
      have h1 := h.1
      unfold pinDrive at h1
      split at h1
      · rename_i hp
        split at h1
        · rw [ite_eq_left hp]; exact Option.some.inj h1
        · simp at h1
      · rename_i hp
        rw [ite_eq_right hp]; exact Option.some.inj h1

/-- What holds for the value of every run holds in every cycle. -/
theorem forall_expand {α : Type _} {p : α → Bool} {r : List (Nat × α)} (h : (r.all fun x => p x.2) = true) :
    ∀ x ∈ Lanes.expand r, p x = true := by
  intro x hx
  obtain ⟨y, hy, hx⟩ := List.mem_flatMap.mp hx
  rw [(List.mem_replicate.mp hx).2]
  exact List.all_eq_true.mp h y hy

end Corollary.Proofs
