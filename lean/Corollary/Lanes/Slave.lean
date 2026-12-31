import Corollary.Lanes.Chip

/-!
# An I2C target per lane

`I2cSlave`, the model of an I2C target in `Corollary.Programs.I2c`, for all lanes at once. (Slave is
the older word for a target.) Its SDA level, its shift register and its bytes are packed. SCL, the
counters and the phase are there only once, because the clock is the same in every lane.
`Slave.query` puts everything that the next step needs to know about the data into one word, and
`Slave.next_at` says that with the right answer the step is `I2cSlave.step` in every lane.
-/

namespace Corollary.Lanes

/-- `I2cSlave` in every lane. -/
structure Slave where
  sda : Fin 8
  scl : Fin 8
  readData : List Nat
  sclPrev : Bool
  sdaPrev : Nat
  active : Bool
  bitCnt : Nat
  shift : Nat
  byteIdx : Nat
  reading : Bool
  ackPhase : Bool
  readIdx : Nat
  driveLow : Nat
  received : List Nat
  deriving DecidableEq

/-- The target in lane `a`. -/
def Slave.at (m : Slave) (a : Nat) : I2cSlave :=
  { sda := m.sda, scl := m.scl, readData := m.readData.map (get 8 · a), sclPrev := m.sclPrev
    sdaPrev := flag m.sdaPrev a, active := m.active, bitCnt := m.bitCnt, shift := (get 8 m.shift a).toNat
    byteIdx := m.byteIdx, reading := m.reading, ackPhase := m.ackPhase, readIdx := m.readIdx
    driveLow := flag m.driveLow a, received := m.received.map fun X => (get 8 X a).toNat }

/-- The target before a run, in every lane, with the bytes `rd` to hand out. -/
def Slave.start (u : Nat) (sda scl : Fin 8) (rd : List Nat) : Slave :=
  { sda := sda, scl := scl, readData := rd, sclPrev := true, sdaPrev := u, active := false, bitCnt := 0, shift := 0
    byteIdx := 0, reading := false, ackPhase := false, readIdx := 0, driveLow := 0, received := [] }

/-- In a lane, `Slave.start` is a fresh target with that lane's bytes. -/
theorem Slave.start_at {n a : Nat} (ha : a < n) (sda scl : Fin 8) (rd : List Nat) :
    (Slave.start (ones n) sda scl rd).at a = { sda := sda, scl := scl, readData := rd.map (get 8 · a) } := by
  simp [Slave.start, Slave.at, flag_ones ha]

/-- `k m`, with every field of `m` that changes computed first. -/
def Slave.norm {β : Type _} (m : Slave) (k : Slave → β) : β :=
  match m with
  | ⟨sda, scl, rd, cp, dp, ac, bc, sh, bi, re, ak, ri, dl, rc⟩ =>
      forceBool cp fun cp => force dp fun dp => forceBool ac fun ac => force bc fun bc => force sh fun sh =>
      force bi fun bi => forceBool re fun re => forceBool ak fun ak => force ri fun ri => force dl fun dl =>
      forceList rc fun rc => k ⟨sda, scl, rd, cp, dp, ac, bc, sh, bi, re, ak, ri, dl, rc⟩

/-- `Slave.norm` doesn't change the value. -/
@[simp] theorem Slave.norm_eq {β : Type _} (m : Slave) (k : Slave → β) : m.norm k = k m := by
  cases m; simp [Slave.norm]

/-- `I2cSlave.readBit` in every lane, as a flag. -/
def Slave.readBit (u : Nat) (m : Slave) (bit : Nat) : Nat :=
  (nth m.readData m.readIdx (rep u (0xFF : BitVec 8)) >>> (7 - bit)) &&& u

/-- What the next step needs to know about the data, when SDA and SCL have the flags `D` and `C`:
bit 0 is SCL, bit 1 a START, bit 2 a STOP, bit 3 a missing acknowledge after a byte that was read,
bit 4 the read bit of the address byte. -/
def Slave.query (u : Nat) (m : Slave) (D C : Nat) : Nat :=
  C ||| (if m.sclPrev then ((m.sdaPrev &&& (D ^^^ u) &&& C) <<< 1) ||| (((m.sdaPrev ^^^ u) &&& D &&& C) <<< 2) else 0) |||
    (if m.ackPhase && m.reading && decide (m.byteIdx > 0) && !m.sclPrev then (D &&& C) <<< 3 else 0) |||
    (if m.sclPrev && !m.ackPhase && decide (m.bitCnt = 8) && decide (m.byteIdx = 0) then (m.shift &&& (C ^^^ u) &&& u) <<< 4 else 0)

/-- `I2cSlave.step` in every lane. `D` are the flags of SDA, and `w` is the answer to `Slave.query`. -/
def Slave.next (u : Nat) (m : Slave) (D : Nat) (w : Word) : Slave :=
  let c := w.getLsbD 0
  if w.getLsbD 1 then
    { m with active := true, bitCnt := 0, shift := 0, byteIdx := 0, reading := false, ackPhase := false
             driveLow := 0, sclPrev := c, sdaPrev := D }
  else if w.getLsbD 2 then
    { m with active := false, driveLow := 0, ackPhase := false, sclPrev := c, sdaPrev := D }
  else if !m.active then { m with sclPrev := c, sdaPrev := D }
  else if c && !m.sclPrev then
    if m.ackPhase then { m with reading := m.reading && !w.getLsbD 3, sclPrev := c, sdaPrev := D }
    else if m.reading && decide (m.byteIdx > 0) then { m with bitCnt := m.bitCnt + 1, sclPrev := c, sdaPrev := D }
    else { m with shift := ((m.shift <<< 1) &&& rep u (0xFE : BitVec 8)) ||| D, bitCnt := m.bitCnt + 1
                  sclPrev := c, sdaPrev := D }
  else if !c && m.sclPrev then
    if m.ackPhase then
      let readIdx := if m.reading && decide (m.byteIdx > 0) then m.readIdx + 1 else m.readIdx
      { m with ackPhase := false, bitCnt := 0, shift := 0, byteIdx := m.byteIdx + 1, readIdx := readIdx
               driveLow := if m.reading then ({ m with readIdx := readIdx } : Slave).readBit u 0 ^^^ u else 0
               sclPrev := c, sdaPrev := D }
    else if m.bitCnt = 8 then
      let reading := if m.byteIdx = 0 then w.getLsbD 4 else m.reading
      { m with ackPhase := true, reading := reading
               received := if m.reading && decide (m.byteIdx > 0) then m.received else m.received ++ [m.shift]
               driveLow := if reading && decide (m.byteIdx > 0) then 0 else u
               sclPrev := c, sdaPrev := D }
    else if m.reading && decide (m.byteIdx > 0) then
      { m with driveLow := m.readBit u m.bitCnt ^^^ u, sclPrev := c, sdaPrev := D }
    else { m with sclPrev := c, sdaPrev := D }
  else { m with sclPrev := c, sdaPrev := D }

/-- The target stays on its pin. -/
theorem Slave.next_sda (u : Nat) (m : Slave) (D : Nat) (w : Word) : (m.next u D w).sda = m.sda := by
  simp only [Slave.next]
  repeat' split
  all_goals rfl

/-- Whether two targets differ only in their data, if at all. -/
def Slave.same (m m' : Slave) : Bool :=
  m.bitCnt == m'.bitCnt && m.sda == m'.sda && m.scl == m'.scl && m.readData.length == m'.readData.length &&
    m.sclPrev == m'.sclPrev && m.active == m'.active && m.byteIdx == m'.byteIdx && m.reading == m'.reading &&
    m.ackPhase == m'.ackPhase && m.readIdx == m'.readIdx && m.received.length == m'.received.length

/-- The target with the data of `m` in the lanes of `A` and of `m'` in the lanes of `B`. -/
def Slave.join (A B : Nat) (m m' : Slave) : Slave :=
  { m with readData := List.zipWith (pick A B) m.readData m'.readData, sdaPrev := pick A B m.sdaPrev m'.sdaPrev
           shift := pick A B m.shift m'.shift, driveLow := pick A B m.driveLow m'.driveLow
           received := List.zipWith (pick A B) m.received m'.received }

section Correct

variable {n a : Nat}

/-- In a lane, the joined target is one of the two. -/
theorem Slave.join_at (ha : a < n) (T : Nat) {m m' : Slave} (h : m.same m' = true) :
    (m.join (lanesOf (ones n) T) (lanesOf (ones n) (T ^^^ ones n)) m').at a = if flag T a then m.at a else m'.at a := by
  obtain ⟨_, _, rd, _, _, _, _, _, _, _, _, _, _, rc⟩ := m
  obtain ⟨_, _, rd', _, _, _, _, _, _, _, _, _, _, rc'⟩ := m'
  simp only [Slave.same, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, hrd⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, hrc⟩ := h
  subst h1 h2 h3 h5 h6 h7 h8 h9 h10
  simp only [Slave.join, Slave.at, get_pick ha T (by decide : 8 ≤ 64), flag_pick ha T,
    map_get_pick (by decide : 8 ≤ 64) ha T _ _ hrd, map_pick (by decide : 8 ≤ 64) ha T BitVec.toNat _ _ hrc]
  cases flag T a <;> rfl

/-- In a lane, the bit to send is the one of that lane's target. -/
theorem Slave.readBit_at (ha : a < n) (m : Slave) (bit : Nat) :
    flag (m.readBit (ones n) bit) a = (m.at a).readBit bit := by
  have hn : get 8 (nth m.readData m.readIdx (rep (ones n) (0xFF : BitVec 8))) a =
      (m.readData.map (get 8 · a)).getD m.readIdx 0xFF := by
    have := nth_map (get 8 · a) (rep (ones n) (0xFF : BitVec 8)) m.readData m.readIdx
    rw [get_rep (by decide) ha] at this
    rw [← this, nth_eq]
  rw [Slave.readBit, flag_and, flag_ones ha, Bool.and_true, flag_shiftRight (w := 8) (by omega), hn]
  rfl

/-- Flags shifted up by `j` are bit `j` of their lanes, and nothing else. -/
theorem testBit_flag_shl {L i j : Nat} (hL : L &&& ones n = L) (hi : i < 64) (hj : j < 64) :
    (L <<< j).testBit (64 * a + i) = (decide (i = j) && flag L a) := by
  have hz : ∀ p, p % 64 ≠ 0 → L.testBit p = false := by
    intro p hp
    rw [← hL, Nat.testBit_and, ← lane_index p, testBit_ones (Nat.mod_lt _ (by decide))]
    simp [hp]
  rw [Nat.testBit_shiftLeft]
  by_cases h : i = j
  · subst h
    simp [flag, show 64 * a + i - i = 64 * a by omega]
  · by_cases hle : j ≤ 64 * a + i
    · rw [hz _ (by omega)]; simp [h]
    · simp [h, hle]

/-- In a lane, shifting a bit into a byte doubles it and adds the bit, modulo 256. -/
theorem get_shiftIn8 (ha : a < n) (X D : Nat) (hD : D &&& ones n = D) :
    (get 8 (((X <<< 1) &&& rep (ones n) (0xFE : BitVec 8)) ||| D) a).toNat =
      ((get 8 X a).toNat * 2 + (if flag D a = true then 1 else 0)) % 256 := by
  have h : get 8 (((X <<< 1) &&& rep (ones n) (0xFE : BitVec 8)) ||| D) a =
      (get 8 X a <<< 1) ||| (if flag D a = true then 1 else 0) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hd : D.testBit (64 * a + i) = (decide (i = 0) && flag D a) := by
      have := testBit_flag_shl (a := a) (i := i) (j := 0) hD (by omega) (by decide)
      simpa using this
    have hm : ∀ i, i < 8 → (0xFE : BitVec 8).getLsbD i = decide (1 ≤ i) := by decide
    rw [getLsbD_get, Nat.testBit_or, Nat.testBit_and, hd, testBit_rep (by decide) (by omega) ha, hm i hi,
      Nat.testBit_shiftLeft, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, getLsbD_get]
    by_cases h0 : i = 0
    · subst h0; cases flag D a <;> simp
    · have h1 : 64 * a + i - 1 = 64 * a + (i - 1) := by omega
      have h2 : (if flag D a = true then (1 : BitVec 8) else 0).getLsbD i = false := by
        cases flag D a
        · simp
        · have : ∀ i, i < 8 → i ≠ 0 → (1 : BitVec 8).getLsbD i = false := by decide
          exact this i hi h0
      rw [h1, h2]
      simp [h0, hi, show 1 ≤ i by omega, show 1 ≤ 64 * a + i by omega, show i - 1 < 8 by omega]
  rw [h]
  generalize get 8 X a = v
  cases flag D a <;> revert v <;> decide +kernel

/-- A bit of a number that is only there if `c` holds. -/
theorem testBit_ite (c : Bool) (X j : Nat) : (if c = true then X else 0).testBit j = (c && X.testBit j) := by
  cases c <;> simp

/-- **One step of the target.** In every lane that gives the answer, the packed target does what
`I2cSlave.step` does. -/
theorem Slave.next_at (ha : a < n) (m : Slave) {D C : Nat} (hD : D &&& ones n = D) (hC : C &&& ones n = C)
    {w : Word} (h : get 32 (m.query (ones n) D C) a = w) :
    (m.next (ones n) D w).at a = (m.at a).step (flag D a) (flag C a) ∧ w.getLsbD 0 = flag C a := by
  have mask : ∀ X Y : Nat, Y &&& ones n = Y → (X &&& Y) &&& ones n = X &&& Y := by
    intro X Y hY; rw [Nat.and_assoc, hY]
  have bits : ∀ i, i < 32 → w.getLsbD i = ((((decide (i = 0) && flag C a) ||
      (m.sclPrev && ((decide (i = 1) && (flag m.sdaPrev a && (flag D a != true) && flag C a)) ||
        (decide (i = 2) && ((flag m.sdaPrev a != true) && flag D a && flag C a))))) ||
      ((m.ackPhase && m.reading && decide (m.byteIdx > 0) && !m.sclPrev) && (decide (i = 3) && (flag D a && flag C a)))) ||
      ((m.sclPrev && !m.ackPhase && decide (m.bitCnt = 8) && decide (m.byteIdx = 0)) &&
        (decide (i = 4) && (flag m.shift a && (flag C a != true) && true)))) := by
    intro i hi
    have hc0 : C.testBit (64 * a + i) = (decide (i = 0) && flag C a) := by
      have := testBit_flag_shl (a := a) (i := i) (j := 0) hC (by omega) (by decide)
      simpa using this
    have h1 := testBit_flag_shl (a := a) (i := i) (j := 1) (mask (m.sdaPrev &&& (D ^^^ ones n)) C hC) (by omega) (by decide)
    have h2 := testBit_flag_shl (a := a) (i := i) (j := 2) (mask ((m.sdaPrev ^^^ ones n) &&& D) C hC) (by omega) (by decide)
    have h3 := testBit_flag_shl (a := a) (i := i) (j := 3) (mask D C hC) (by omega) (by decide)
    have h4 := testBit_flag_shl (a := a) (i := i) (j := 4) (mask (m.shift &&& (C ^^^ ones n)) (ones n) (Nat.and_self _))
      (by omega) (by decide)
    simp only [flag_and, flag_xor, flag_ones ha] at h1 h2 h3 h4
    rw [← h, getLsbD_get, Slave.query]
    simp only [Nat.testBit_or, testBit_ite, hc0, h1, h2, h3, h4, hi, decide_true, Bool.true_and]
  have b0 : w.getLsbD 0 = flag C a := by rw [bits 0 (by decide)]; simp
  have b1 : w.getLsbD 1 = (m.sclPrev && (flag m.sdaPrev a && !flag D a && flag C a)) := by
    rw [bits 1 (by decide)]; simp
  have b2 : w.getLsbD 2 = (m.sclPrev && (!flag m.sdaPrev a && flag D a && flag C a)) := by
    rw [bits 2 (by decide)]; simp
  have b3 : w.getLsbD 3 = (m.ackPhase && m.reading && decide (m.byteIdx > 0) && !m.sclPrev && (flag D a && flag C a)) := by
    rw [bits 3 (by decide)]; simp
  have b4 : w.getLsbD 4 = (m.sclPrev && !m.ackPhase && decide (m.bitCnt = 8) && decide (m.byteIdx = 0) &&
      (flag m.shift a && !flag C a)) := by
    rw [bits 4 (by decide)]; simp
  clear bits h
  refine ⟨?_, b0⟩
  have hs := get_shiftIn8 ha m.shift D hD
  have hr : ∀ r bit, flag (({ m with readIdx := r } : Slave).readBit (ones n) bit) a =
      (({ m with readIdx := r } : Slave).at a).readBit bit :=
    fun r bit => Slave.readBit_at ha _ bit
  have hr0 := fun bit => Slave.readBit_at ha m bit
  have ho : flag (m.shift) a = decide ((get 8 m.shift a).toNat % 2 = 1) := by
    rw [flag_eq_get (w := 8) (by decide)]
    generalize get 8 m.shift a = v
    revert v; decide +kernel
  simp only [Slave.next, b0, b1, b2, b3, b4]
  obtain ⟨sda, scl, rd, cp, dp, ac, bc, sh, bi, re, ak, ri, dl, rc⟩ := m
  simp only [Slave.at] at *
  cases hc : flag C a <;> cases cp
  · -- SCL stays low
    cases ac <;> simp [I2cSlave.step]
  · -- SCL falls
    cases ac
    · simp [I2cSlave.step]
    · cases ak
      · by_cases h8 : bc = 8
        · by_cases h0 : bi = 0
          · cases re <;> simp [I2cSlave.step, h8, h0, ho, flag_ones ha]
          · cases re <;> simp [I2cSlave.step, h8, h0, flag_ones ha, Nat.pos_of_ne_zero h0]
        · cases re <;> by_cases h0 : bi > 0 <;> simp [I2cSlave.step, h8, h0, hr0, flag_ones ha]
      · cases re <;> by_cases h0 : bi > 0 <;> simp [I2cSlave.step, h0, hr, flag_ones ha] <;> rfl
  · -- SCL rises
    cases ac
    · simp [I2cSlave.step]
    · cases ak <;> cases re <;> by_cases h0 : bi > 0 <;> cases hd : flag D a <;> simp_all [I2cSlave.step]
  · -- SCL stays high
    cases flag dp a <;> cases hd : flag D a <;> cases ac <;> simp [I2cSlave.step, hd]

end Correct

end Corollary.Lanes
