import Corollary.Lanes.Trace
import Corollary.Programs.Jtag

/-!
# Sampling JTAG at clock edges

JTAG is the port that boards use for testing and debugging. The host gives a clock (TCK), a mode
line (TMS) and data (TDI), and the device answers on TDO. Here TDO is wired to TDI, and for every
byte:

* `jtag_loopback`: eight pairs of TMS and TDI bits go out, and the eight TDI bits come back at the
  low end of the word.
* `jtag_tdi_bits`, `jtag_tms_bits`: what stands on TDI and TMS at the rising edges of TCK is their
  byte, most significant bit first.

These are at divider 2, and `jtag_tdi_bits_div1` and `jtag_tms_bits_div1` say the same at divider 1.
At divider 1 the loopback does *not* give the byte back (`jtag_loopback_div1_fails`), because the
input synchronizer is two clocks late and TCK is high for only two clocks.
-/

namespace Corollary.Proofs

open Programs

-- the kernel evaluates the runs, and the elaborator must not try to
attribute [local irreducible] runCollect ChipState.step ChipState.hostWrite
set_option maxRecDepth 100000
set_option maxHeartbeats 0
-- one evaluation at a time, so that their memory does not add up
set_option Elab.async false

/-- The chip with the JTAG program at divider `d`, switched on, and one word of eight pairs in its
TX FIFO. -/
def jtagStart (d : Nat) (tms tdi : BitVec 8) : ChipState :=
  push (enable (loaded jtagSm (jtag d)) (1 <<< jtagSm)) jtagSm (jtagWord tms tdi)

/-- The run of the JTAG program until the eight pairs are out, with TDO wired to TDI. -/
def jtagRun (d : Nat) (tms tdi : BitVec 8) : List ChipOut × ChipState × Env :=
  runCollect (jtagStart d tms tdi) (.loopback [(jtagTdi, jtagTdo)]) (8 * 4 * d + 12 * d + 12)

/-- For every byte on TDI, with a fixed pattern on TMS: the byte comes back through the loopback,
and TDI has its bits at the rising edges of TCK. One evaluation over all bytes shows both.
`jtag_loopback` and `jtag_tdi_bits` say them one by one. -/
theorem jtag_tdi (tdi : BitVec 8) : ((jtagRun 2 0x0F tdi).2.1.sm jtagSm).rx.data = [tdi.setWidth 32] ∧
    sampleAtRises (pinTrace (jtagRun 2 0x0F tdi).1 jtagTck) (pinTrace (jtagRun 2 0x0F tdi).1 jtagTdi) = msbBits tdi := by
  obtain ⟨r, h1, h2⟩ := Lanes.collect_all (w := 8) (N := fun _ => 8 * 4 * 2 + 12 * 2 + 12)
    (F := enable (loaded jtagSm (jtag 2)) (1 <<< jtagSm)) (ws := [(0, fun tdi => jtagWord 0x0F tdi)])
    (p := .loop [(jtagTdi, jtagTdo)]) (sched := fun _ => []) (segs := Lanes.still 8 (8 * 4 * 2 + 12 * 2 + 12))
    (P := fun tdi r st _ => (st.sm jtagSm).rx.data == [tdi.setWidth 32] &&
      Lanes.edgesOf true (fun x => Lanes.pinOf jtagTck x.1) (fun x => Lanes.pinOf jtagTdi x.1) r false == msbBits tdi)
    (st := jtagStart 2 0x0F) (env := fun _ => .loopback [(jtagTdi, jtagTdo)])
    (by decide +kernel) (by decide +kernel) (fun _ => rfl) (fun _ => rfl) tdi
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  refine ⟨h2.1, ?_⟩
  rw [jtagRun, h1, Lanes.pinTrace_expand, Lanes.pinTrace_expand, Lanes.sampleAtRises_expand]
  exact h2.2

/-- **The eight TDI bits come back through the loopback**, at the low end of the word. -/
theorem jtag_loopback : ∀ tdi : BitVec 8, ((jtagRun 2 0x0F tdi).2.1.sm jtagSm).rx.data = [tdi.setWidth 32] :=
  fun tdi => (jtag_tdi tdi).1

/-- **TDI at the rising edges of TCK is the byte**, most significant bit first. -/
theorem jtag_tdi_bits :
    ∀ tdi : BitVec 8,
      sampleAtRises (pinTrace (jtagRun 2 0x0F tdi).1 jtagTck) (pinTrace (jtagRun 2 0x0F tdi).1 jtagTdi) = msbBits tdi :=
  fun tdi => (jtag_tdi tdi).2

/-- A pin at the TCK rising edges at divider `d`, from one evaluation over every byte. `word b` is
what the host queues. -/
theorem jtag_bits_of_check {d pin : Nat} {word : BitVec 8 → Word}
    (hs : (enable (loaded jtagSm (jtag d)) (1 <<< jtagSm)).sms.size = numSM)
    (h : Lanes.check (2 ^ 8) (enable (loaded jtagSm (jtag d)) (1 <<< jtagSm)) (fun _ => []) (fun _ => 8 * 4 * d + 12 * d + 12)
      (Lanes.still 8 (8 * 4 * d + 12 * d + 12)) [Lanes.start 8 (enable (loaded jtagSm (jtag d)) (1 <<< jtagSm)) [(0, word)]
        (.loop [(jtagTdi, jtagTdo)]) .idle] (List.range (2 ^ 8)) (fun a r _ =>
      Lanes.edgesOf true (fun x => Lanes.pinOf jtagTck x.1) (fun x => Lanes.pinOf pin x.1) r false == msbBits (BitVec.ofNat 8 a)) = true)
    (b : BitVec 8) :
    let outs := (runCollect (push (enable (loaded jtagSm (jtag d)) (1 <<< jtagSm)) jtagSm (word b)) (.loopback [(jtagTdi, jtagTdo)])
      (8 * 4 * d + 12 * d + 12)).1
    sampleAtRises (pinTrace outs jtagTck) (pinTrace outs pin) = msbBits b := by
  obtain ⟨r, h1, h2⟩ := Lanes.collect_all (w := 8) (N := fun _ => 8 * 4 * d + 12 * d + 12) (sched := fun _ => [])
    (P := fun b r _ _ => Lanes.edgesOf true (fun x => Lanes.pinOf jtagTck x.1) (fun x => Lanes.pinOf pin x.1) r false == msbBits b)
    (st := fun b => push (enable (loaded jtagSm (jtag d)) (1 <<< jtagSm)) jtagSm (word b)) (env := fun _ => .loopback [(jtagTdi, jtagTdo)])
    hs h (fun _ => rfl) (fun _ => rfl) b
  intro outs
  rw [show outs = _ from h1, Lanes.pinTrace_expand, Lanes.pinTrace_expand, Lanes.sampleAtRises_expand]
  exact eq_of_beq h2

/-- **TMS at the rising edges of TCK is its byte**, most significant bit first, for every pattern of
TMS. -/
theorem jtag_tms_bits :
    ∀ tms : BitVec 8,
      sampleAtRises (pinTrace (jtagRun 2 tms 0x00).1 jtagTck) (pinTrace (jtagRun 2 tms 0x00).1 jtagTms) = msbBits tms :=
  jtag_bits_of_check (word := fun tms => jtagWord tms 0x00) (by decide +kernel) (by decide +kernel)

/-! ## Divider 1, the setting of the emitted image -/

/-- At divider 1, too, TDI at the rising edges of TCK is the byte, most significant bit first. -/
theorem jtag_tdi_bits_div1 :
    ∀ tdi : BitVec 8,
      sampleAtRises (pinTrace (jtagRun 1 0x0F tdi).1 jtagTck) (pinTrace (jtagRun 1 0x0F tdi).1 jtagTdi) = msbBits tdi :=
  jtag_bits_of_check (word := jtagWord 0x0F) (by decide +kernel) (by decide +kernel)

/-- At divider 1, too, TMS at the rising edges of TCK is its byte, most significant bit first. -/
theorem jtag_tms_bits_div1 :
    ∀ tms : BitVec 8,
      sampleAtRises (pinTrace (jtagRun 1 tms 0x00).1 jtagTck) (pinTrace (jtagRun 1 tms 0x00).1 jtagTms) = msbBits tms :=
  jtag_bits_of_check (word := fun tms => jtagWord tms 0x00) (by decide +kernel) (by decide +kernel)

/-- At divider 1 the byte 0x01 does not come back through the loopback. -/
theorem jtag_loopback_div1_fails : ((jtagRun 1 0x0F 0x01).2.1.sm jtagSm).rx.data ≠ [(0x01 : BitVec 8).setWidth 32] := by
  decide +kernel

end Corollary.Proofs
