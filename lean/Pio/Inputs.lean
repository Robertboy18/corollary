import Pio.Every

/-!
# Which pin levels does a program see?

A level at a pad takes three clocks to the machines of the RP2040, or one where INPUT_SYNC_BYPASS is
set (`Inlet.seen_after`), and a pad has its new level one clock after the instruction that sets it.
So a machine sees its own output after four clocks, or two, as section 3.5.6.1 of the datasheet
says. On Corollary the way is shorter (`Block.sees` in `Pio/Verilog.lean`), and a program can tell
the two apart only by what it looks at.

`gpiosOf` are the GPIOs (the numbered pins) at which an instruction looks, and `Block.gpios` those
at which the machines of a block look in one clock. The rest of the levels has no part in what the
block does in this clock (`clock_gpios`).
-/

namespace Pio

/-! ## The way in -/

/-- The registers of the way in after `n` clocks with the levels `pads t` at the GPIOs in clock
`t`. -/
def Inlet.run (bypass : BitVec 32) (pads : Nat → BitVec 32) (i : Inlet) : Nat → Inlet
  | 0 => i
  | n + 1 => (i.run bypass pads n).clock bypass (pads n)

/-- **The machines see a pad three clocks later**, or one clock later past the synchronizer. An
instruction in clock `t` sets a pad for clock `t + 1`, so this is the "four-cycle delay" of 3.5.6.1
for "a state machine observing its own outputs", and "two-cycle" with the synchronizer bypassed. -/
theorem Inlet.seen_after (bypass : BitVec 32) (pads : Nat → BitVec 32) (i : Inlet) (t : Nat) {k : Nat} (hk : k < 32) :
    (i.run bypass pads (t + 3)).seen.getLsbD k = (if bypass.getLsbD k then pads (t + 2) else pads t).getLsbD k := by
  show (put bypass (pads (t + 2)) (pads t)).getLsbD k = _
  simp only [put, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hk, decide_true, Bool.true_and]
  cases bypass.getLsbD k <;> simp

/-! ## The levels that matter -/

/-- The GPIOs at which an attempt at `w` looks, as a mask: those of `JMP PIN`, `WAIT GPIO`,
`WAIT PIN` and `IN PINS`, and all of them for a `MOV` from the pins. -/
def gpiosOf (c : Config) (w : BitVec 16) : BitVec 32 :=
  match (w.extractLsb' 13 3).toNat with
  | 0 => if w.extractLsb' 5 3 = 6#3 then 1#32 <<< c.jmpPin.toNat else 0
  | 1 => if w.extractLsb' 5 2 = 0#2 then 1#32 <<< (w.extractLsb' 0 5).toNat
      else if w.extractLsb' 5 2 = 1#2 then 1#32 <<< ((c.inBase.toNat + (w.extractLsb' 0 5).toNat) % 32) else 0
  | 2 => if w.extractLsb' 5 3 = 0#3 then pins c.inBase (bits (w.extractLsb' 0 5)) else 0
  | 5 => if w.extractLsb' 0 3 = 0#3 then BitVec.allOnes 32 else 0
  | _ => 0

/-- Two words that agree under the mask `m` agree in each of its bits. -/
theorem same_bit {m v v' : BitVec 32} (h : m &&& (v ^^^ v') = 0) {k : Nat} (hk : m.getLsbD k = true) : v.getLsbD k = v'.getLsbD k := by
  have := congrArg (·.getLsbD k) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, hk, Bool.true_and, BitVec.ofNat_eq_ofNat, BitVec.getLsbD_zero] at this
  revert this
  cases v.getLsbD k <;> cases v'.getLsbD k <;> decide

/-- Two words that agree everywhere are the same. -/
theorem same_all {v v' : BitVec 32} (h : BitVec.allOnes 32 &&& (v ^^^ v') = 0) : v = v' :=
  BitVec.eq_of_getLsbD_eq fun k hk => same_bit h (by rw [BitVec.getLsbD_allOnes]; exact decide_eq_true hk)

/-- The mask of GPIO `k` has bit `k` set. -/
theorem getLsbD_one {k : Nat} (hk : k < 32) : (1#32 <<< k).getLsbD k = true := by simp [hk]

/-- The mask of `n` GPIOs from `base` on has each of them. -/
theorem getLsbD_pins {base : BitVec 5} {n k : Nat} (hn : n ≤ 32) (hk : k < n) : (pins base n).getLsbD ((base.toNat + k) % 32) = true := by
  have hb : base.toNat < 32 := base.isLt
  unfold pins
  rw [BitVec.getLsbD_rotateLeft, Nat.mod_eq_of_lt hb]
  have one : ∀ j, j = k → (BitVec.ofNat 32 (2 ^ n - 1)).getLsbD j = true := by
    rintro j rfl
    rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    simp [hk, show j < 32 by omega]
  by_cases h : base.toNat + k < 32
  · rw [Nat.mod_eq_of_lt h, ite_eq_right (by omega), decide_eq_true h, Bool.true_and]
    exact one _ (by omega)
  · rw [show (base.toNat + k) % 32 = base.toNat + k - 32 by omega, ite_eq_left (by omega)]
    exact one _ (by omega)

/-- If two sets of levels agree on the `n` GPIOs from `base` on, `IN PINS, n` reads the same from
both. -/
theorem low_pins {base : BitVec 5} {n : Nat} (hn : n ≤ 32) {v v' : BitVec 32} (h : pins base n &&& (v ^^^ v') = 0) :
    low n (v.rotateRight base.toNat) = low n (v'.rotateRight base.toNat) := by
  have hb : base.toNat < 32 := base.isLt
  have key : ∀ v : BitVec 32, ∀ k, k < 32 → (v.rotateRight base.toNat).getLsbD k = v.getLsbD ((base.toNat + k) % 32) := by
    intro v k hk
    rw [BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt hb]
    by_cases h : k < 32 - base.toNat
    · rw [ite_eq_left h, Nat.mod_eq_of_lt (by omega)]
    · rw [ite_eq_right h, decide_eq_true hk, Bool.true_and, show (base.toNat + k) % 32 = k - (32 - base.toNat) by omega]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [low, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
  by_cases h1 : k < n
  · rw [key v k hk, key v' k hk, same_bit h (getLsbD_pins hn h1)]
  · simp [h1]

/-- An attempt at an instruction depends on no GPIO but those of `gpiosOf`. -/
theorem execute_gpios (c : Config) (id : Nat) (f : BitVec 8) {g g' : BitVec 32} (s : State) (w : BitVec 16) (h : gpiosOf c w &&& (g ^^^ g') = 0) :
    execute c id ⟨g, f⟩ s w = execute c id ⟨g', f⟩ s w := by
  have five : ∀ k : BitVec 5, (1#32 <<< k.toNat).getLsbD k.toNat = true := fun k => getLsbD_one k.isLt
  unfold execute
  unfold gpiosOf at h
  generalize w.extractLsb' 13 3 = op at h ⊢
  rcases cases3 op with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [BitVec.reduceToNat] at h ⊢
  · generalize w.extractLsb' 5 3 = q at h ⊢
    rcases cases3 q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try rfl
    rw [ite_eq_left rfl] at h
    simp only [jmp, BitVec.reduceToNat, same_bit h (five _)]
  · generalize w.extractLsb' 5 2 = q at h ⊢
    rcases cases2 q with rfl | rfl | rfl | rfl
    · rw [ite_eq_left rfl] at h
      simp only [wait, BitVec.reduceToNat, same_bit h (five _)]
    · rw [ite_eq_right (by decide), ite_eq_left rfl] at h
      simp only [wait, BitVec.reduceToNat, same_bit h (getLsbD_one (Nat.mod_lt _ (by decide)))]
    · rfl
    · rfl
  · generalize w.extractLsb' 5 3 = q at h ⊢
    rcases cases3 q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try rfl
    rw [ite_eq_left rfl] at h
    have hn : bits (w.extractLsb' 0 5) ≤ 32 := by
      unfold bits; split
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (w.extractLsb' 0 5).isLt
    simp only [inSource, BitVec.reduceToNat, Option.map_some, shiftIn, low_pins hn h]
  · generalize w.extractLsb' 0 3 = q at h ⊢
    rcases cases3 q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try rfl
    rw [ite_eq_left rfl] at h
    rw [same_all h]
  · rfl

/-- The GPIOs at which a machine looks in this clock, as a mask. -/
def Machine.gpios (c : Config) (mem : BitVec 5 → BitVec 16) (on : Bool) (m : Machine) : BitVec 32 := if m.Tries on then gpiosOf c (m.s.word mem) else 0

/-- In a clock, a machine depends on no GPIO but those of `Machine.gpios`. -/
theorem Machine.clock_gpios (c : Config) (id : Nat) (mem : BitVec 5 → BitVec 16) (on : Bool) (f : BitVec 8) {g g' : BitVec 32} (m : Machine)
    (h : m.gpios c mem on &&& (g ^^^ g') = 0) : m.clock c id mem on ⟨g, f⟩ = m.clock c id mem on ⟨g', f⟩ := by
  unfold Machine.clock
  by_cases h1 : m.s.forced = true ∨ on = true ∧ m.count ≤ 1
  · rw [ite_eq_left h1, ite_eq_left h1]
    unfold cycle
    by_cases h2 : m.s.Idle
    · rw [ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right h2]
      unfold Machine.gpios at h
      rw [ite_eq_left ⟨h1, h2⟩] at h
      rw [execute_gpios c id f m.s _ h]
  · rw [ite_eq_right h1, ite_eq_right h1]

section

variable (c : Fin 3 → Config) (mem : BitVec 5 → BitVec 16) (on : Fin 3 → Bool)

/-- The GPIOs at which the machines of a block look in this clock, as a mask. -/
def Block.gpios (b : Block) : BitVec 32 :=
  (b.get 0).gpios (c 0) mem (on 0) ||| (b.get 1).gpios (c 1) mem (on 1) ||| (b.get 2).gpios (c 2) mem (on 2)

variable {c mem on}

/-- What has nothing in common with `a` and `b` together has nothing in common with either. -/
theorem or_and_zero {a b v : BitVec 32} (h : (a ||| b) &&& v = 0) : a &&& v = 0 ∧ b &&& v = 0 := by
  constructor <;>
  · apply BitVec.eq_of_getLsbD_eq; intro i _
    have := congrArg (·.getLsbD i) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.ofNat_eq_ofNat, BitVec.getLsbD_zero] at this ⊢
    revert this
    cases a.getLsbD i <;> cases b.getLsbD i <;> cases v.getLsbD i <;> decide

/-- The machine `m` depends on no GPIO but those of `Block.gpios`. -/
theorem Block.clock_get {b : Block} {g g' : BitVec 32} (h : b.gpios c mem on &&& (g ^^^ g') = 0) (f : BitVec 8) (m : Fin 3) :
    (b.get m).clock (c m) m mem (on m) ⟨g, f⟩ = (b.get m).clock (c m) m mem (on m) ⟨g', f⟩ := by
  obtain ⟨h1, h2⟩ := or_and_zero h
  obtain ⟨h0, h1⟩ := or_and_zero h1
  exact Machine.clock_gpios _ _ _ _ _ _ (by match m with | 0 => exact h0 | 1 => exact h1 | 2 => exact h2)

/-- What a block does in a clock, and what it does to pins and flags, depends on no GPIO but those
of `Block.gpios`. -/
theorem Block.machines_gpios {b : Block} {g g' : BitVec 32} (h : b.gpios c mem on &&& (g ^^^ g') = 0) :
    b.machines c mem on g = b.machines c mem on g' ∧ b.effect c mem on g = b.effect c mem on g' := by
  constructor
  · unfold Block.machines
    have h0 : b.m0.clock (c 0) 0 mem (on 0) ⟨g, b.irq⟩ = b.m0.clock (c 0) 0 mem (on 0) ⟨g', b.irq⟩ := Block.clock_get h b.irq 0
    have h1 : b.m1.clock (c 1) 1 mem (on 1) ⟨g, b.irq⟩ = b.m1.clock (c 1) 1 mem (on 1) ⟨g', b.irq⟩ := Block.clock_get h b.irq 1
    have h2 : b.m2.clock (c 2) 2 mem (on 2) ⟨g, b.irq⟩ = b.m2.clock (c 2) 2 mem (on 2) ⟨g', b.irq⟩ := Block.clock_get h b.irq 2
    dsimp only
    rw [h0, h1, h2]
  · funext m
    unfold Block.effect
    rw [Block.clock_get h b.irq m]

/-- A read of an RX FIFO does not change where the machines look. -/
theorem Block.gpios_served (b : Block) (bus : Option Bus) : (b.served bus).gpios c mem on = b.gpios c mem on := by
  cases bus with
  | none => rfl
  | some a => cases a with
    | pop m => match m with | 0 | 1 | 2 => rfl
    | _ => rfl

/-- A refill of the OSR doesn't change where a machine looks. -/
theorem gpios_refill (k : Config) (d : Config) (o : Bool) (m : Machine) : ({ m with s := refill k m.s } : Machine).gpios d mem o = m.gpios d mem o := by
  obtain ⟨x, y, z, h⟩ := refill_with (c := k) m.s
  rw [h]; rfl

/-- After a refill of every machine's OSR, the machines of the block look at the same GPIOs as
before. -/
theorem Block.gpios_filled (b : Block) : (b.filled c).gpios c mem on = b.gpios c mem on := by
  unfold Block.gpios
  rw [Block.get_filled, Block.get_filled, Block.get_filled, gpios_refill, gpios_refill, gpios_refill]

/-- A way of a block to move in a clock that depends on no levels but those at which its machines
look. -/
def Looks (c : Fin 3 → Config) (mem : BitVec 5 → BitVec 16) (on : Fin 3 → Bool) (clock : BitVec 32 → Option Bus → Block → Option Block) : Prop :=
  ∀ {g g' : BitVec 32} (bus : Option Bus) {b : Block}, b.gpios c mem on &&& (g ^^^ g') = 0 → clock g bus b = clock g' bus b

/-- `Block.clock` depends on no GPIO but those at which the machines look in this clock. -/
theorem clock_gpios : Looks c mem on (Block.clock c mem on) := by
  intro g g' bus b h
  unfold Block.clock
  rw [(Block.machines_gpios (b := b.served bus) (by rw [Block.gpios_served]; exact h)).1]

/-- `calmClock` depends on no GPIO but those at which the machines look in this clock. -/
theorem calm_gpios : Looks c mem on (calmClock c mem on) := by
  intro g g' bus b h
  have h1 := (Block.machines_gpios (b := b.served bus) (by rw [Block.gpios_served]; exact h)).2
  have h2 : (b.served bus).Calm c mem on g ↔ (b.served bus).Calm c mem on g' :=
    ⟨fun k => ⟨k.clean, by rw [← h1]; exact k.flags⟩, fun k => ⟨k.clean, by rw [h1]; exact k.flags⟩⟩
  unfold calmClock
  simp only [h2, clock_gpios bus h]

/-- `promptClock` depends on no GPIO but those at which the machines look in this clock. -/
theorem prompt_gpios : Looks c mem on (promptClock c mem on) := by
  intro g g' bus b h
  exact calm_gpios bus (by rw [Block.gpios_filled]; exact h)

/-- A program that runs no data as an instruction looks only where its own words do. -/
theorem gpios_fetched {b : Block} (h : ∀ m, (b.get m).s.latch = none) {M : BitVec 32} (hm : ∀ m a, gpiosOf (c m) (mem a) &&& ~~~M = 0) :
    b.gpios c mem on &&& ~~~M = 0 := by
  have one : ∀ m, (b.get m).gpios (c m) mem (on m) &&& ~~~M = 0 := by
    intro m
    unfold Machine.gpios
    split
    · unfold State.word; rw [h m]; exact hm m _
    · exact BitVec.zero_and
  unfold Block.gpios
  rw [BitVec.and_or_distrib_right, BitVec.and_or_distrib_right, one 0, one 1, one 2]
  decide

end

end Pio
