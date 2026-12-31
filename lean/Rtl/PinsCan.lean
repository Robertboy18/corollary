import Rtl.Boot
import Corollary.Proofs.Can

/-!
# CAN transmit pins

These are theorems about the Verilog with the image `can_tx` as `corollary emit` writes it, at
divider 5, which is 1 Mbit/s at 25 MHz. After a reset the host loads the program on machine 0 over
the SPI port, queues the three words of one frame, switches the machine on and leaves the port
alone. The frame has the identifier 0x123 and one data byte `b`. CAN_TX is `uo_out[6]`, which the
chip always drives, and CAN_RX is `ui_in[6]`.

* `pins_can_tx`: CAN_TX on every clock from reset to the end of the run, on a bus that nobody else
  drives.
* `pins_can_ack`: CAN_TX again, now with the node model of `Corollary.Programs.Can` on the bus, the
  RX FIFO inside the chip at the end (not a host read), and how many frames the node has
  acknowledged. The node follows the length code and the stuff bits. It doesn't check the CRC.

The host's encoder makes the queued words and also the bits `canFrame` that the theorems compare
with. That these bits are a frame with this identifier and this byte is `canReceive_canFrame`: the
receiver model, which checks the CRC, reads them.

From reset until the program has set the pin, 4,236 clocks (169 us at 25 MHz), CAN_TX is low, which
is dominant. The node takes this for the start of a frame and acknowledges it, so it counts two
frames.
-/

namespace Rtl.Chip
open Corollary Corollary.Proofs Corollary.Programs

-- the kernel evaluates the runs, and the elaborator must not try to
attribute [local irreducible] runCollect Lanes.World.run ChipState.step ChipState.hostWrite
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The writes of a host that sends one CAN frame with the data byte `b`. -/
def canW (b : BitVec 8) : List (BitVec 7 × Word) := bootW canTxSm (canTx canDiv) (canWords canId [b])

/-! ## The node during the boot -/

/-- The node after `k` clocks with CAN_TX at `x`, one state after the other. -/
def nodeFor (x : Bool) : Nat → CanNode → CanNode
  | 0, m => m
  | k + 1, m => Lanes.forceNode (m.step (x && !m.driveLow)) (nodeFor x k)

/-- `nodeFor` is `nodeRun` with the same level on every clock. -/
theorem nodeFor_eq (x : Bool) : ∀ (k : Nat) (m : CanNode), nodeFor x k m = (nodeRun m (List.replicate k x)).2
  | 0, _ => rfl
  | k + 1, m => by rw [nodeFor, Lanes.forceNode_eq, nodeFor_eq x k, List.replicate_succ, nodeRun]

/-- What the node does in one clock depends only on CAN_TX. -/
theorem node_pads (m : CanNode) (ht : m.tx = canTxPin) (c : Nat) (o : ChipOut) :
    ((Env.canNode m).pads c o).2 = .canNode (m.step (Lanes.pinOf canTxPin o && !m.driveLow)) := by
  have e : decide (drivenLevel o m.tx = true ∧ ¬m.driveLow = true) = (Lanes.pinOf canTxPin o && !m.driveLow) := by
    rw [ht, show drivenLevel o canTxPin = Lanes.pinOf canTxPin o from rfl]
    cases Lanes.pinOf canTxPin o <;> cases m.driveLow <;> rfl
  rw [← e]; rfl

/-- After the clocks in which the chip shows `os`, the CAN node beside it is in the state that
`nodeRun` gives for the levels of CAN_TX in `os`. -/
theorem beside_node : ∀ (os : List ChipOut) (k : Nat) (a b : BitVec 20) (m : CanNode), m.tx = canTxPin →
    (beside os k (a, b, .canNode m)).2.2 = .canNode (nodeRun m (os.map (Lanes.pinOf canTxPin))).2
  | [], _, _, _, _, _ => rfl
  | o :: os, k, a, b, m, h => by
      rw [beside, List.map_cons, nodeRun]
      dsimp only
      rw [node_pads m h, beside_node os (k + 1) _ _ _ ((step_pins m _).1.trans h)]

/-- An idle node beside a chip that leaves the bus recessive. The pads of the last two clocks are
those of an idle bus. -/
theorem beside_recessive {o : ChipOut} (ho : Lanes.pinOf canTxPin o = true) : ∀ (j k : Nat) (a b : BitVec 20) (m : CanNode),
    m.tx = canTxPin → m.rx = canRxPin → m.active = false → m.driveLow = false →
      beside (List.replicate (j + 2) o) k (a, b, .canNode m) =
        (UartTx.idlePads o, UartTx.idlePads o, .canNode (nodeRun m (List.replicate (j + 2) true)).2) := by
  have one : ∀ (m : CanNode), m.tx = canTxPin → m.rx = canRxPin → m.active = false → m.driveLow = false → ∀ c,
      (Env.canNode m).pads c o = (UartTx.idlePads o, .canNode (m.step true)) ∧ (m.step true).active = false ∧ (m.step true).driveLow = false := by
    intro m ht hr ha hd c
    have hs : (m.step true).active = false ∧ (m.step true).driveLow = false := by simp [CanNode.step, ha, hd]
    have h := pads_node m ht hr [(0, BitVec.allOnes 20)] c o (by rw [ho, hd]; simp [hs.2, rxLevel, Lanes.extAt])
    rw [ho, hd] at h
    exact ⟨h, hs⟩
  intro j
  induction j with
  | zero =>
      intro k a b m ht hr ha hd
      obtain ⟨h1, h2, h3⟩ := one m ht hr ha hd k
      obtain ⟨h4, -, -⟩ := one _ ((step_pins m true).1.trans ht) ((step_pins m true).2.trans hr) h2 h3 (k + 1)
      simp only [List.replicate_succ, List.replicate_zero, beside, h1, h4, nodeRun, hd, h3, Bool.not_false, Bool.and_true]
  | succ j ih =>
      intro k a b m ht hr ha hd
      obtain ⟨h1, h2, h3⟩ := one m ht hr ha hd k
      rw [List.replicate_succ, beside]
      dsimp only
      rw [h1, ih (k + 1) _ _ _ ((step_pins m true).1.trans ht) ((step_pins m true).2.trans hr) h2 h3, List.replicate_succ (n := j + 2), nodeRun, hd]
      rfl

/-- The writes that load the program. -/
def canLoadW : List (BitVec 7 × Word) := loadW canTxSm (canTx canDiv)
/-- The chip after the writes `canLoadW`, with the levels of an idle bus in its synchronizer. -/
def canLoaded : ChipState :=
  withSync (UartTx.idlePads (loaded canTxSm (canTx canDiv)).outputs) (UartTx.idlePads (loaded canTxSm (canTx canDiv)).outputs)
    (loaded canTxSm (canTx canDiv))

/-- The writes `canLoadW` lead to the chip `canLoaded`. -/
theorem can_boots : Boots canLoadW canLoaded := Boots.sync ⟨by decide +kernel, by decide +kernel⟩ _ _

/-- From reset, while the CAN transmitter is loaded, CAN_TX is low for 4,236 clocks and then high
for 654, until the machine is on. -/
theorem can_boot_low : Lanes.squash (Lanes.mapRuns (Lanes.pinOf canTxPin) (bootRuns canLoadW)) = Lanes.squash [(4236, false), (654, true)] := by
  decide +kernel

/-- After the load CAN_TX is high. -/
theorem can_boot_high : Lanes.pinOf canTxPin canLoaded.outputs = true := by decide +kernel

/-- The node when the machine is switched on. It's idle, and it has acknowledged what it took for a
frame. -/
def canBooted : CanNode := nodeAt true 1955 false 0 34 2 false 0 true false 1

/-- The boot leaves the node in the state `canBooted`. -/
theorem can_boot_node : beside (outsBefore canLoadW 3 canLoaded.outputs) 0 (0, 0, canNodeEnv) =
    (UartTx.idlePads canLoaded.outputs, UartTx.idlePads canLoaded.outputs, .canNode canBooted) := by
  have hm : (Lanes.expand (bootRuns canLoadW)).map (Lanes.pinOf canTxPin) = List.replicate 4236 false ++ List.replicate 654 true := by
    rw [Lanes.map_expand, Lanes.expand_congr can_boot_low]
    simp only [Lanes.expand_cons, Lanes.expand_nil, List.append_nil]
  obtain ⟨m, h1⟩ : ∃ m, m = nodeFor true 654 (nodeFor false 4236 canNodeStart) := ⟨_, rfl⟩
  have h2 : (nodeFor true 654 (nodeFor false 4236 canNodeStart)).active = false ∧ (nodeFor true 654 (nodeFor false 4236 canNodeStart)).driveLow = false ∧
      Lanes.sameNode (nodeFor true 1301 (nodeFor true 654 (nodeFor false 4236 canNodeStart))) canBooted = true := by decide +kernel
  rw [← h1] at h2
  have h3 : (nodeRun canNodeStart ((Lanes.expand (bootRuns canLoadW)).map (Lanes.pinOf canTxPin))).2 = m := by
    rw [hm, nodeRun_append, h1, nodeFor_eq, nodeFor_eq]
  have hp : m.tx = canTxPin ∧ m.rx = canRxPin := by
    rw [← h3]; exact nodeRun_pins _ canNodeStart
  have h4 := beside_node (Lanes.expand (bootRuns canLoadW)) 0 0 0 canNodeStart rfl
  rw [h3] at h4
  rw [outsBefore, bootOuts, beside_append, show canNodeEnv = .canNode canNodeStart from rfl]
  generalize beside (Lanes.expand (bootRuns canLoadW)) 0 (0, 0, .canNode canNodeStart) = y at h4
  obtain ⟨y1, y2, y3⟩ := y
  dsimp only at h4
  rw [h4, show 326 * 3 + 323 = 1299 + 2 from rfl, beside_recessive can_boot_high 1299 _ _ _ m hp.1 hp.2 h2.1 h2.2.1, ← nodeFor_eq]
  rw [Lanes.eq_of_sameNode h2.2.2]

/-! ## The run -/

/-- The CAN transmitter in every lane when its machine is switched on, with the three words in the
TX FIFO. -/
def canReady (u : Nat) (Ws : List Nat) : Lanes.Chip × Lanes.Hosts :=
  ((Ws.take 3).foldl (fun c X => c.act (some (.push 0 X))) (Lanes.Chip.of u (enable canLoaded (1 : Fin 16))), .idle)

/-- In the lane of `b` that's the chip that is ready to send `b`. -/
theorem canReady_at (b : BitVec 8) : (canReady (Lanes.ones 256) canCols).1.at (enable canLoaded (1 : Fin 16)) b.toNat =
    ready canLoaded canTxSm (canWords canId [b]) (1 <<< canTxSm) := by
  have key : ∀ (Xs : List Nat) (c : Lanes.Chip), (Xs.foldl (fun c X => c.act (some (.push 0 X))) c).at (enable canLoaded (1 : Fin 16)) b.toNat =
      (Xs.map (Lanes.get 32 · b.toNat)).foldl (fun st v => push st canTxSm v) (c.at (enable canLoaded (1 : Fin 16)) b.toNat) := by
    intro Xs
    induction Xs with
    | nil => intro c; rfl
    | cons X Xs ih =>
        intro c
        rw [List.foldl_cons, ih, Lanes.Chip.act_at]
        rfl
  have hs := (atRest_iff.mp can_boots.rest).1
  have he : (enable canLoaded (1 : Fin 16)).sms.size = numSM := by rw [Lanes.enable_eq hs]; exact hs
  rw [canReady, key, Lanes.Chip.at_of b.isLt _ he, List.map_take, (canCols_get b).1]
  exact (ready_eq (0 : Fin 3) (1 : Fin 16) _ hs).symm

/-- The evaluation on which `pins_can_tx` and `pins_can_ack` rest: the packed model passes its check
for all 256 bytes. -/
theorem can_runs : canRuns 11 (3 + canCycles) (enable canLoaded (1 : Fin 16)) canReady = true := by decide +kernel

/-- CAN_TX from reset to the end of the run: low while the program is loaded, high, and then the
frame at 25 clocks a bit. -/
def canPins (b : BitVec 8) : List Bool :=
  List.replicate 4236 false ++ List.replicate 1966 true ++ (canFrame canId [b]).flatMap (List.replicate canBitCycles) ++
    List.replicate (canCycles - 8 - canBitCycles * (canFrame canId [b]).length) true

/-- The outputs of the boot and of the run, put together. -/
theorem canPins_eq (b : BitVec 8) {outs : List ChipOut} (h : outs.map (Lanes.pinOf canTxPin) = Lanes.expand (lineOf 11 (3 + canCycles) (canFrame canId [b]))) :
    pinTrace (outsBefore canLoadW 3 canLoaded.outputs ++ outs) canTxPin = canPins b := by
  have ho : Lanes.squash (Lanes.mapRuns (Lanes.pinOf canTxPin) (bootRuns canLoadW ++ [(326 * 3 + 323, canLoaded.outputs)])) =
      Lanes.squash [(4236, false), (1955, true)] := by decide +kernel
  show (outsBefore canLoadW 3 canLoaded.outputs ++ outs).map (Lanes.pinOf canTxPin) = _
  rw [List.map_append, outsBefore_map _ ho, h, expand_lineOf, canPins]
  simp only [Lanes.expand_cons, Lanes.expand_nil, List.append_nil, List.append_assoc]
  rw [← List.append_assoc (List.replicate 1955 true), List.replicate_append_replicate]
  rfl

/-- **One frame at the pins, with the emitted image.** For every byte `b`, CAN_TX is low for 4,236
clocks from reset, high for 1,966, and then carries the frame, with its CRC and its stuff bits, for
exactly 25 clocks a bit. After that it stays high. -/
theorem pins_can_tx (b : BitVec 8) : pinTrace (onPins (canW b) canCycles canQuietEnv).1 canTxPin = canPins b := by
  have h := onPins_collect can_boots (sm := canTxSm) (by decide) (canWords canId [b]) (1 <<< canTxSm) canCycles (env := canQuietEnv)
    (env' := canQuietEnv) (beside_high (by simp [highUntil]))
    (by simp only [later, List.map_cons, List.map_nil, Nat.zero_sub]; rfl) rfl (settles_sync _ _ _ _ _ _)
  have k := (quiet_of_runs (by decide) can_runs b (canReady_at b) rfl).1
  have hr : onPins (canW b) canCycles canQuietEnv = onPins (sessionW canLoadW canTxSm (canWords canId [b]) (1 <<< canTxSm) []) canCycles canQuietEnv := rfl
  have hl : (canWords canId [b]).length = 3 := by rw [canWords, List.length_cons, length_packWords _ (length_frames b).1]
  rw [hl] at h
  rw [hr, h.1]
  refine canPins_eq b ?_
  rw [Lanes.runCollect_eq, List.map_map]
  exact k

/-- **The frame is acknowledged at the pins.** With the node on the bus, CAN_TX is the same as in
`pins_can_tx`. The RX FIFO holds one word, 0, which is the dominant ACK slot as the transmitter
sampled it. The node has acknowledged two frames, this one and what it took for one before the
program set the pin. -/
theorem pins_can_ack (b : BitVec 8) :
    let run := onPins (canW b) canCycles canNodeEnv
    pinTrace run.1 canTxPin = canPins b ∧ rxOfR run.2.1.chip canTxSm = [0] ∧ (nodeOf run.2.2).map (·.acks) = some 2 := by
  have hl : (canWords canId [b]).length = 3 := by rw [canWords, List.length_cons, length_packWords _ (length_frames b).1]
  have h := onPins_collect can_boots (sm := canTxSm) (by decide) (canWords canId [b]) (1 <<< canTxSm) canCycles (env := canNodeEnv)
    (e := .canNode canBooted) (env' := .canNode canBooted) (by rw [hl]; exact can_boot_node) rfl rfl (settles_sync _ _ _ _ _ _)
  obtain ⟨k1, k2, k3⟩ := node_of_runs (by decide) can_runs b (canReady_at b) rfl (m := canBooted) (ak := 1) rfl rfl (by decide +kernel)
  have later_node : ∀ (k : Nat) (env : Env), nodeOf (later k env) = nodeOf env := fun k env => by cases env <;> rfl
  intro run
  have hr : run = onPins (sessionW canLoadW canTxSm (canWords canId [b]) (1 <<< canTxSm) []) canCycles canNodeEnv := rfl
  rw [Lanes.runCollect_eq] at h
  rw [hr]
  refine ⟨?_, (h.2.1 canTxSm).trans k2, ?_⟩
  · rw [h.1, hl]
    exact canPins_eq b (by rw [List.map_map]; exact k1)
  · rw [← later_node (onClock canLoadW (canWords canId [b]).length), h.2.2.2]; exact k3

end Rtl.Chip
