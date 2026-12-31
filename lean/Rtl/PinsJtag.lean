import Rtl.Boot
import Corollary.Proofs.Jtag

/-!
# JTAG pins

These are theorems about the Verilog with the JTAG program on it. After a reset the host loads the
program over the SPI port, queues one word with eight TMS and eight TDI bits, switches the machine
on and leaves the port alone. What we look at is TCK, TDI and TMS (`uo_out[1..3]`, always driven) in
every clock from reset. TDO is wired to TDI.

`pins_jtag_tdi` and `pins_jtag_tms` are about the image as `corollary emit` writes it, at divider 1.
`pins_jtag_loopback_div2` is about what the machine receives, at divider 2, and looks at the RX FIFO
inside the chip, not at a host read. At divider 1 this loopback doesn't return the byte
(`jtag_loopback_div1_fails`).
-/

namespace Rtl.Chip
open Corollary Corollary.Proofs Corollary.Programs

-- the kernel evaluates the runs, and the elaborator must not try to
attribute [local irreducible] runCollect ChipState.step ChipState.hostWrite
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The writes of a host that shifts the bytes `tms` and `tdi` out over JTAG, at divider `d`. -/
def jtagW (d : Nat) (tms tdi : BitVec 8) : List (BitVec 7 × Word) := bootW jtagSm (jtag d) [jtagWord tms tdi]

/-- TCK hasn't risen before the machine is on, so its rising edges from reset on are those of the
run. -/
theorem sampleAtRises_append {a c b d : List Bool} (h : ∀ x ∈ a, x = false) (hl : a.length = b.length) :
    sampleAtRises (a ++ c) (b ++ d) = sampleAtRises c d := by
  have key : ∀ (a b : List Bool), (∀ x ∈ a, x = false) → a.length = b.length →
      sampleAtRises.go (a ++ c) (b ++ d) false = sampleAtRises.go c d false := by
    intro a
    induction a with
    | nil => intro b _ hl; rw [List.length_nil] at hl; rw [List.length_eq_zero_iff.mp hl.symm]; rfl
    | cons x a ih =>
        intro b h hl
        cases b with
        | nil => simp at hl
        | cons y b =>
            have hx := h x List.mem_cons_self
            subst hx
            rw [List.cons_append, List.cons_append, sampleAtRises.go]
            simpa using ih b (fun x hx => h x (List.mem_cons_of_mem _ hx)) (by simpa using hl)
  exact key a b h hl

/-- In the session `jtagW` at the pins, the levels of all pins at the rising edges of TCK, and the
RX FIFO at the end, are those of the model's run `jtagRun`. -/
theorem jtag_run {d n : Nat} (hn : 3 + n = 8 * 4 * d + 12 * d + 12) (hb : Boots (loadW jtagSm (jtag d)) (loaded jtagSm (jtag d)))
    (ho : Lanes.squash (Lanes.mapRuns (Lanes.pinOf jtagTck) (bootRuns (loadW jtagSm (jtag d)) ++ [(326 * 1 + 323, (loaded jtagSm (jtag d)).outputs)])) =
      Lanes.squash [(onClock (loadW jtagSm (jtag d)) 1, false)])
    (tms tdi : BitVec 8) (hm : blindTwice (jtagStart d tms tdi) = true) :
    let run := onPins (jtagW d tms tdi) n (.loopback [(jtagTdi, jtagTdo)])
    (∀ pin, sampleAtRises (pinTrace run.1 jtagTck) (pinTrace run.1 pin) =
        sampleAtRises (pinTrace (jtagRun d tms tdi).1 jtagTck) (pinTrace (jtagRun d tms tdi).1 pin)) ∧
      rxOfR run.2.1.chip jtagSm = ((jtagRun d tms tdi).2.1.sm jtagSm).rx.data := by
  have h := onPins_loop hb (sm := jtagSm) (by decide) [jtagWord tms tdi] (1 <<< jtagSm) n [(jtagTdi, jtagTdo)]
    (S := jtagStart d tms tdi) (ready_eq 0 1 _ (atRest_iff.mp hb.rest).1) (settles_blind hm _ _ _)
  simp only [List.length_singleton] at h
  rw [hn] at h
  intro run
  have hr : run = onPins (sessionW (loadW jtagSm (jtag d)) jtagSm [jtagWord tms tdi] (1 <<< jtagSm) []) n
      (.loopback [(jtagTdi, jtagTdo)]) := rfl
  refine ⟨fun pin => ?_, by rw [hr]; exact h.2.1 jtagSm⟩
  have e : ∀ pin, pinTrace run.1 pin = (outsBefore (loadW jtagSm (jtag d)) 1 (loaded jtagSm (jtag d)).outputs).map (Lanes.pinOf pin) ++
      pinTrace (jtagRun d tms tdi).1 pin := fun pin => by
    rw [hr, h.1]
    exact List.map_append
  rw [e, e]
  refine sampleAtRises_append (fun x hx => ?_) (by simp)
  rw [outsBefore_map _ ho] at hx
  simp only [Lanes.expand_cons, Lanes.expand_nil, List.append_nil] at hx
  exact (List.mem_replicate.mp hx).2

/-- **TDI at the pins, with the emitted image.** From reset on TCK rises eight times, and TDI at
these edges is the byte, the most significant bit first. The TMS bits are fixed at `0x0F`. -/
theorem pins_jtag_tdi (tdi : BitVec 8) :
    let outs := (onPins (jtagW 1 0x0F tdi) 53 (.loopback [(jtagTdi, jtagTdo)])).1
    sampleAtRises (pinTrace outs jtagTck) (pinTrace outs jtagTdi) = msbBits tdi := by
  have hm : ∀ tdi, blindTwice (jtagStart 1 0x0F tdi) = true := by decide +kernel
  exact ((jtag_run (by decide) ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) 0x0F tdi (hm tdi)).1 jtagTdi).trans
    (jtag_tdi_bits_div1 tdi)

/-- **TMS at the pins, with the emitted image.** From reset on TCK rises eight times, and TMS at
these edges is the byte, the most significant bit first. The TDI bits are fixed at zero. -/
theorem pins_jtag_tms (tms : BitVec 8) :
    let outs := (onPins (jtagW 1 tms 0x00) 53 (.loopback [(jtagTdi, jtagTdo)])).1
    sampleAtRises (pinTrace outs jtagTck) (pinTrace outs jtagTms) = msbBits tms := by
  have hm : ∀ tms, blindTwice (jtagStart 1 tms 0x00) = true := by decide +kernel
  exact ((jtag_run (by decide) ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) tms 0x00 (hm tms)).1 jtagTms).trans
    (jtag_tms_bits_div1 tms)

/-- **What the machine receives at divider 2**, with TDO wired to TDI. TDI at the eight rising edges
of TCK is the byte, and the RX FIFO holds it once, in the low bits of a word. This isn't the emitted
image, which runs at divider 1. -/
theorem pins_jtag_loopback_div2 (tdi : BitVec 8) :
    let run := onPins (jtagW 2 0x0F tdi) 97 (.loopback [(jtagTdi, jtagTdo)])
    sampleAtRises (pinTrace run.1 jtagTck) (pinTrace run.1 jtagTdi) = msbBits tdi ∧ rxOfR run.2.1.chip jtagSm = [tdi.setWidth 32] := by
  have hm : ∀ tdi, blindTwice (jtagStart 2 0x0F tdi) = true := by decide +kernel
  have h := jtag_run (d := 2) (n := 97) (by decide) ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) 0x0F tdi (hm tdi)
  exact ⟨(h.1 jtagTdi).trans (jtag_tdi_bits tdi), h.2.trans (jtag_loopback tdi)⟩

end Rtl.Chip
