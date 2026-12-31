import Rtl.Boot
import Corollary.Proofs.I2c
import Corollary.Proofs.Drives

/-!
# I2C controller pins

These are theorems about the Verilog with the image `i2c` as `corollary emit` writes it, at divider
1. It does one transfer with the target model of `Corollary.Programs.I2c` on SDA (`uio[5]`) and SCL
(`uio[6]`). After a reset the host loads the program on machine 1 over the SPI port, queues four
words (the TX FIFO holds no more), switches the machine on, sends the other five words, one per 326
clocks, and leaves the port alone.

The target acknowledges every address and every byte, doesn't stretch the clock, and records the
bytes it receives, the address byte first. What we look at is what the target received, the RX FIFO
and the interrupt flags inside the chip at the end (not a host read), and that the chip never drives
a bus line high. The waveform and its timing aren't covered here. For the model,
`i2c_write_delivers` has them.

While the program is loaded, the chip pulls SDA and SCL low together for 653 clocks, because the
write to GPIO_OEINV comes before the pin directions. The two lines fall and rise in the same clock,
so the target model sees no START in it.
-/

namespace Rtl.Chip
open Corollary Corollary.Proofs Corollary.Programs

-- the kernel evaluates the runs, and the elaborator must not try to
attribute [local irreducible] ChipState.step ChipState.hostWrite
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- one evaluation at a time, so that their memory does not add up
set_option Elab.async false

/-- The chip pulls pin `k` low. -/
def pulls (o : ChipOut) (k : Nat) : Bool := o.uioOe.getLsbD k && !o.uioOut.getLsbD k

/-- The levels of the pads on a bus with a pull-up on each line, while the target drives nothing. -/
def busPads (sda scl : Nat) (o : ChipOut) : BitVec 20 :=
  (List.range 20).foldl (fun acc p =>
    let lvl := if p = sda then !pulls o sda else if p = scl then !pulls o scl else drivenLevel o p
    if lvl then acc ||| ((1 : BitVec 20) <<< p) else acc) 0

/-- The target `m`, with both lines of the bus at the level `x` when it last looked. -/
def slaveWith (m : I2cSlave) (x : Bool) : Env := .i2cSlave { m with sclPrev := x, sdaPrev := x }

/-- A target that no START has reached does nothing as long as the chip pulls both lines low or
neither. -/
theorem slaveWith_pads {m : I2cSlave} (ha : m.active = false) (hd : m.driveLow = false) {o : ChipOut} (h : pulls o m.sda = pulls o m.scl)
    (c : Nat) (x : Bool) : (slaveWith m x).pads c o = (busPads m.sda m.scl o, slaveWith m (!pulls o m.scl)) := by
  obtain ⟨sda, scl, rd, _, _, act, bc, sh, bi, re, ak, ri, dl, rc⟩ := m
  obtain rfl : act = false := ha
  obtain rfl : dl = false := hd
  have step : ∀ x y : Bool, (I2cSlave.mk sda scl rd x x false bc sh bi re ak ri false rc).step y y =
      I2cSlave.mk sda scl rd y y false bc sh bi re ak ri false rc := by
    intro x y
    cases x <;> cases y <;> rfl
  have e : ∀ k, (o.uioOe.getLsbD k = true ∧ ¬o.uioOut.getLsbD k = true) = (pulls o k = true) := by
    intro k; simp only [pulls]; cases o.uioOe.getLsbD k <;> cases o.uioOut.getLsbD k <;> simp
  have h : pulls o sda = pulls o scl := h
  simp only [slaveWith, Env.pads, busPads]
  simp only [e, h]
  simp only [Bool.false_eq_true, not_false_eq_true, and_true, decide_not, Bool.decide_eq_true, step]
  refine Prod.ext ?_ rfl
  dsimp only
  congr 1
  funext acc p
  by_cases h1 : p = sda
  · simp only [h1, ite_true]; cases pulls o scl <;> rfl
  · by_cases h2 : p = scl
    · simp only [h2, ite_true]; cases pulls o scl <;> split <;> rfl
    · simp only [h1, h2, ite_false]

/-- The target of `Corollary.Proofs.I2c` beside a boot that never pulls just one of the two lines
low and lets go of both at its end. -/
theorem beside_slave (m : I2cMaster) (rs : List (BitVec 8)) {r : List (Nat × ChipOut)} {k : Nat} {o : ChipOut}
    (h : (r.all fun x => pulls x.2 m.sda == pulls x.2 m.scl) = true) (h1 : pulls o m.sda = false) (h2 : pulls o m.scl = false) :
    beside (bootOuts r k o) 0 (0, 0, m.env rs) = (busPads m.sda m.scl o, busPads m.sda m.scl o, m.env rs) := by
  have hp := fun (o : ChipOut) h => slaveWith_pads (m := { sda := m.sda, scl := m.scl, readData := rs }) rfl rfl (o := o) h
  refine beside_peer (S := fun e => ∃ x, e = slaveWith { sda := m.sda, scl := m.scl, readData := rs } x) ⟨true, rfl⟩ ?_ ?_
  · rintro c _ ⟨x, rfl⟩ y hy
    exact ⟨_, by rw [hp _ (eq_of_beq (List.all_eq_true.mp h y hy)) c x]⟩
  · rintro c _ ⟨x, rfl⟩
    rw [hp o (h1.trans h2.symm) c x, h2]
    rfl

/-- The writes of a host that does the transfer `words` with the I2C controller: four words before
the machine is on, the others after. -/
def i2cW (words : List Word) : List (BitVec 7 × Word) := bootW i2cSm (i2c 1) (words.take 4) (words.drop 4)

/-- The chip never drives a bus line high. -/
def openDrain (m : I2cMaster) (r : List (Nat × ChipOut)) : Bool :=
  r.all fun x => !(pinDrive m.sda x.2 == some true) && !(pinDrive m.scl x.2 == some true)

/-- Moving the time line doesn't change the target. -/
theorem slaveOf_later (k : Nat) (env : Env) : slaveOf (later k env) = slaveOf env := by cases env <;> rfl

/-- One transfer of the controller `m` for every byte `b`, from one evaluation. The writes `L` leave
the chip `st`, with the controller on machine 1. The host queues `fs.map (· b)`, switches the
machines of `mask` on and sends `gs.map (· b)`, and the target holds `rs.map (· b)`. `Q` is what
holds of the RX FIFOs, the target and the interrupt flags at the end. -/
theorem i2c_run (m : I2cMaster) {L : List (BitVec 7 × Word)} {st : ChipState} (mask : Fin 16) (fs gs : List (BitVec 8 → Word))
    (rs : List (BitVec 8 → BitVec 8)) (n : Nat) (Q : BitVec 8 → (Nat → List Word) → Option I2cSlave → BitVec 8 → Bool)
    (hp : m.sda < 8 ∧ m.scl < 8) (hb : Boots L st)
    (hq : ((bootRuns L ++ [(1, st.outputs)]).all fun x => pulls x.2 m.sda == pulls x.2 m.scl) = true)
    (ho : openDrain m (bootRuns L ++ [(1, st.outputs)]) = true) (he : pulls st.outputs m.sda = false ∧ pulls st.outputs m.scl = false)
    (h : Lanes.check (2 ^ 8) (withSync (busPads m.sda m.scl st.outputs) (busPads m.sda m.scl st.outputs) (enable st mask))
      (fun _ => []) (fun _ => 3 + (326 * gs.length + n)) (Lanes.still 8 (3 + (326 * gs.length + n)))
      [Lanes.start 8 (withSync (busPads m.sda m.scl st.outputs) (busPads m.sda m.scl st.outputs) (enable st mask))
        (fs.map fun f => ((1 : Fin 3), f)) (m.peer rs) (.ops (actsAt 3 (gs.map (.push 1))))] (List.range (2 ^ 8))
      (fun a r x => (fun b r (st : ChipState) env => openDrain m (Lanes.mapRuns (·.1) r) && Q b (fun k => (st.sm k).rx.data) (slaveOf env) st.shared.irq)
        (BitVec.ofNat 8 a) r x.st x.env) = true) (b : BitVec 8) :
    let run := onPins (sessionW L i2cSm (fs.map (· b)) mask (txW i2cSm (gs.map (· b)))) n (m.env (rs.map (· b)))
    (∀ o ∈ run.1, pinDrive m.sda o ≠ some true ∧ pinDrive m.scl o ≠ some true) ∧
      Q b (rxOfR run.2.1.chip) (slaveOf run.2.2) run.2.1.chip.top.ch_irq_0 = true := by
  have od : ∀ {r : List (Nat × ChipOut)}, openDrain m r = true → ∀ o ∈ Lanes.expand r, pinDrive m.sda o ≠ some true ∧ pinDrive m.scl o ≠ some true := by
    intro r h o ho
    obtain ⟨x, hx, hx'⟩ := List.mem_flatMap.mp ho
    rw [(List.mem_replicate.mp hx').2]
    have := List.all_eq_true.mp h x hx
    simpa using this
  rw [List.all_append, Bool.and_eq_true] at hq
  let env := fun b : BitVec 8 => m.env (rs.map fun f : BitVec 8 → BitVec 8 => f b)
  have hs : ∀ b, beside (outsBefore L fs.length st.outputs) 0 (0, 0, env b) =
      (busPads m.sda m.scl st.outputs, busPads m.sda m.scl st.outputs, env b) := fun b => beside_slave m _ hq.1 he.1 he.2
  have k := onPins_all (w := 8) hb (1 : Fin 3) fs mask (gs.map (.push 1)) n (env := env) (env' := env) hs (fun _ => rfl)
    (peer := m.peer rs) (fun b => m.peer_at hp rs _ b)
    (P := fun b r st env => openDrain m (Lanes.mapRuns (·.1) r) && Q b (fun k => (st.sm k).rx.data) (slaveOf env) st.shared.irq)
    (by rw [List.length_map]; exact h) b
  rw [show (gs.map (LaneW.push (1 : Fin 3))).map (·.at b) = txW i2cSm (gs.map (· b)) by simp only [txW, List.map_map]; rfl] at k
  intro run
  obtain ⟨r, st', h1, h2, h3, h4⟩ := k
  rw [Bool.and_eq_true, slaveOf_later] at h4
  refine ⟨?_, ?_⟩
  · rw [show run.1 = _ from h1]
    intro o ho'
    rcases List.mem_append.mp ho' with ho' | ho'
    · rw [outsBefore, bootOuts] at ho'
      simp only [openDrain, List.all_append, Bool.and_eq_true] at ho
      rcases List.mem_append.mp ho' with ho' | ho'
      · exact od ho.1 o ho'
      · rw [(List.mem_replicate.mp ho').2]
        exact od (r := [(1, st.outputs)]) ho.2 _ (by simp)
    · exact od h4.1 o (by rw [← Lanes.map_expand]; exact ho')
  · rw [show rxOfR run.2.1.chip = _ from funext h2, show run.2.1.chip.top.ch_irq_0 = _ from h3]; exact h4.2

/-- **A write at the pins, with the emitted image.** For every byte `b`, at the end the target has
received the address byte 0x84 and then `b`, and no interrupt flag is up. The program raises one for
a NAK, and the theorem looks at the flags at the end, not on every clock. In no clock since reset
has the chip driven SDA or SCL high. -/
theorem pins_i2c_write (b : BitVec 8) :
    let run := onPins (i2cW (i2cWriteWords picoI2c b)) 700 (picoI2c.env [])
    (∀ o ∈ run.1, pinDrive i2cSda o ≠ some true ∧ pinDrive i2cScl o ≠ some true) ∧
      (slaveOf run.2.2).map I2cSlave.received = some [0x84, b.toNat] ∧ run.2.1.chip.top.ch_irq_0 = 0#8 := by
  have h := i2c_run picoI2c 2 ((picoI2c.startSeq ++ [i2cAddrW]).map fun w _ => w)
    ((fun b => i2cData b true true) :: picoI2c.stopSeq.map fun w _ => w) [] 700
    (fun b _ m irq => decide (m.map I2cSlave.received = some [0x84, b.toNat]) && irq == 0#8) (by decide)
    (L := loadW i2cSm (i2c 1)) (st := loaded i2cSm (i2c 1))
    ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) b
  exact ⟨h.1, of_decide_eq_true (Bool.and_eq_true_iff.mp h.2).1, eq_of_beq (Bool.and_eq_true_iff.mp h.2).2⟩

/-- **A read at the pins, with the emitted image.** For every byte `b` that the target holds, the RX
FIFO holds the address byte 0x85, as the controller read it back from the bus, and then `b`. The
interrupt flags at the end and the open drain are as in `pins_i2c_write`. -/
theorem pins_i2c_read (b : BitVec 8) :
    let run := onPins (i2cW (i2cReadWords picoI2c)) 700 (picoI2c.env [b])
    (∀ o ∈ run.1, pinDrive i2cSda o ≠ some true ∧ pinDrive i2cScl o ≠ some true) ∧
      rxOfR run.2.1.chip i2cSm = [0x85, b.setWidth 32] ∧ run.2.1.chip.top.ch_irq_0 = 0#8 := by
  have h := i2c_run picoI2c 2 ((picoI2c.startSeq ++ [i2cAddrR]).map fun w _ => w)
    ((fun _ => i2cData 0xFF true true) :: picoI2c.stopSeq.map fun w _ => w) [fun v => v] 700
    (fun b rx _ irq => rx i2cSm == [0x85, b.setWidth 32] && irq == 0#8) (by decide)
    (L := loadW i2cSm (i2c 1)) (st := loaded i2cSm (i2c 1))
    ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) b
  exact ⟨h.1, eq_of_beq (Bool.and_eq_true_iff.mp h.2).1, eq_of_beq (Bool.and_eq_true_iff.mp h.2).2⟩

end Rtl.Chip
