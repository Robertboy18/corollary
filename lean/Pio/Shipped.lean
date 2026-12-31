import Pio.Session
import Corollary.Programs.Emitted

/-!
# Shipped firmware images

The theorems of `Pio/Verilog.lean` need a chip that is loaded (`Loads`). A shipped image that is
`IsPio` gives one, and `image_prompt_on_pins` puts its run on the RTL pins, as long as
the block passes the check of `promptClock` and is `steady`. An image that is `Ready` needs no check
of `promptClock` (`image_on_pins`). Both `IsPio` and `Ready` are conditions on the image alone, and
`shipped_pio` and `shipped_ready` list the images that meet them.

Four of the five that are `Ready` look only at pins that they never drive (`shipped_listens`). So
they do on the Verilog, in every session with a stimulus, what they do on an RP2040 whose inputs
change one clock earlier and don't bypass their synchronizers (`image_inputs_on_pins`). The fifth,
`spi_target`, takes in all GPIOs at once with `MOV ISR, ::PINS`, also the one that it drives, so for
it the run has to be `steady`. `shipped_on_pins` is a session with some of the images that use
autopull or autopush, and it passes both checks.
-/

namespace Pio

open Corollary (SMConfig ChipState ChipOut GpioCfg Env)
open Corollary.Programs (Firmware allFirmware)
open Corollary.Proofs
open Rtl.Chip (loadW Boots bootRuns onClock highUntil)

/-- The configuration of the RP2040 that the converter turns into `k`, when there is one. -/
def Config.ofChip (k : SMConfig) : Config where
  clkdivInt := k.clkdiv
  sideEn := k.exec.sideEn
  sidePindir := k.exec.sidePindir
  jmpPin := k.exec.jmpPin
  wrapTop := k.exec.wrapTop
  wrapBottom := k.exec.wrapBottom
  statusSel := k.exec.statusSel
  statusN := k.exec.statusN.setWidth 4
  pullThresh := k.shift.pullThresh
  pushThresh := k.shift.pushThresh
  outShiftdir := k.shift.outShiftRight
  inShiftdir := k.shift.inShiftRight
  autopull := k.shift.autopull
  autopush := k.shift.autopush
  sidesetCount := k.pins.sidesetCount + (if k.exec.sideEn then 1 else 0)
  setCount := k.pins.setCount
  outCount := k.pins.outCount
  inBase := k.pins.inBase
  sidesetBase := k.pins.sidesetBase
  setBase := k.pins.setBase
  outBase := k.pins.outBase

/-- The configurations of the machines of `st`, as those of the RP2040. -/
def configs (st : ChipState) (m : Fin 3) : Config := .ofChip (st.cfg m)

/-- Whether the latch is empty can be decided. -/
instance (s : State) : Decidable s.Fetches := by unfold State.Fetches; infer_instance

/-- Whether these writes load the chip can be decided. -/
instance (ws : List (BitVec 7 × Corollary.Word)) (st : ChipState) : Decidable (Boots ws st) :=
  decidable_of_iff ((Rtl.Chip.chipBoot ws {}).map (·.2) = some (Rtl.Chip.withSync 0 0 st) ∧ Rtl.Chip.atRest st = true)
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.boot, h.rest⟩⟩

/-- The image `fw`, loaded on machine `sm` after reset, is one for the RP2040: the load is blind
(`Boots`), and the configuration of every machine is one that the converter makes. -/
def IsPio (sm : Fin 3) (fw : Firmware) : Prop :=
  Boots (loadW sm fw) (loaded sm fw) ∧
    ∀ m : Fin 3, (loaded sm fw).cfg m = (configs (loaded sm fw) m).chip ∧ (configs (loaded sm fw) m).Fits

/-- The image `fw` is one for the RP2040 (`IsPio`), it uses neither autopush nor autopull, the
datasheet gives every word a meaning, no word runs data as an instruction, and after the load
nothing waits in an instruction latch. -/
def Ready (sm : Fin 3) (fw : Firmware) : Prop :=
  IsPio sm fw ∧ (∀ m : Fin 3, (configs (loaded sm fw) m).autopush = false ∧ (configs (loaded sm fw) m).autopull = false) ∧
    (∀ a : BitVec 5, defined ((loaded sm fw).imemFn a) = true ∧ runsData ((loaded sm fw).imemFn a) = false) ∧
    ∀ m : Fin 3, ((Block.ofChip (loaded sm fw)).get m).s.Fetches

/-- Whether an image is one for the RP2040 can be decided. -/
instance (sm : Fin 3) (fw : Firmware) : Decidable (IsPio sm fw) := by unfold IsPio; infer_instance
/-- Whether an image is ready can be decided. -/
instance (sm : Fin 3) (fw : Firmware) : Decidable (Ready sm fw) := by unfold Ready; infer_instance

/-- A session with the image `fw` on machine `sm`, with a block in the place of the chip
(`onBoard`). `clock` says how the block moves for the configurations and the program of the
image. -/
def onBlock (clock : (Fin 3 → Config) → (BitVec 5 → BitVec 16) → (Fin 3 → Bool) → Inlet → Option Bus → Block → Option Block) (bypass : BitVec 32)
    (sm : Fin 3) (fw : Firmware) (acts : List Act) (env : Env) : Option Trace :=
  let st := loaded sm fw
  onBoard st.gpio bypass (clock (configs st) st.imemFn (· = sm)) (Corollary.Lanes.expand (bootRuns (loadW sm fw))) (.ofChip st) acts env

section

variable {sm : Fin 3} {fw : Firmware}

/-- An image that is `Ready` meets the conditions of the theorems about programs without autopush
and autopull (`Manual`). -/
theorem Ready.manual (h : Ready sm fw) : Manual (configs (loaded sm fw)) (loaded sm fw).imemFn (· = sm) :=
  ⟨fun m => (h.1.2 m).2, h.2.1, h.2.2.1, Or.inl ⟨sm, fun _ hm => decide_eq_false hm⟩⟩

/-- **A shipped image on the RTL pins, with the inputs of the chip.** From reset, the
host loads the image on machine `sm` as its driver does: words, configuration, and instructions that
set levels and directions of the pins. It switches the machine on and does `acts`. For an image that
is `Ready` there is no further condition: the Verilog does what a block of the RP2040 does in the
place of the chip when it gets the levels of the pins as the chip does, beside every environment. -/
theorem image_chip_on_pins (h : Ready sm fw) (bypass : BitVec 32) {acts : List Act} (nf : ∀ m w, .access (.force m w) ∉ acts) (env : Env) :
    ∃ r, onBlock (fun c mem on => asChip (Block.clock c mem on)) bypass sm fw acts env = some r ∧ Plays (host (loadW sm fw ++ [switchOn (· = sm)]) acts) env r :=
  h.manual.chip_on_pins bypass (loads_of_boots h.1.1 fun m => (h.1.2 m).1) h.2.2.2 nf env

/-- **A shipped image on the RTL pins.** The same session with a block of the RP2040 that
has its own way in. The datasheet says what it does, and the Verilog does the same if this run is
`steady`. -/
theorem image_on_pins (h : Ready sm fw) (bypass : BitVec 32) {acts : List Act} (nf : ∀ m w, .access (.force m w) ∉ acts) (env : Env) :
    ∃ r, onBlock (fun c mem on => asRp2040 (Block.clock c mem on)) bypass sm fw acts env = some r ∧
      ((onBlock (fun c mem on => steady c mem on (Block.clock c mem on)) bypass sm fw acts env).isSome = true →
        Plays (host (loadW sm fw ++ [switchOn (· = sm)]) acts) env r) :=
  h.manual.on_pins bypass (loads_of_boots h.1.1 fun m => (h.1.2 m).1) h.2.2.2 nf env

/-- Which pins of GPIO 0 to 7 the image `fw` has as inputs once it is loaded on machine `sm`. -/
def inputsOf (sm : Fin 3) (fw : Firmware) : BitVec 8 := ~~~(Block.ports (.ofChip (loaded sm fw)) (loaded sm fw).gpio).uioOe

/-- The image looks only at its inputs, and turns none of them into an output. The pins are inputs
while it is loaded, too. -/
def Listens (sm : Fin 3) (fw : Firmware) : Prop :=
  (∀ (m : Fin 3) (a : BitVec 5), gpiosOf (configs (loaded sm fw) m) ((loaded sm fw).imemFn a) &&& ~~~inputs (inputsOf sm fw) = 0 ∧
      turnedBy (configs (loaded sm fw) m) ((loaded sm fw).imemFn a) &&& (inputsOf sm fw).setWidth 32 = 0) ∧
    ∀ x ∈ bootRuns (loadW sm fw), x.2.uioOe &&& inputsOf sm fw = 0

/-- Whether an image looks only at its inputs can be decided. -/
instance (sm : Fin 3) (fw : Firmware) : Decidable (Listens sm fw) := by unfold Listens; infer_instance

/-- **A shipped image that looks only at its inputs** does on the Verilog, with any stimulus `s` for
the pads, what it does on an RP2040 whose inputs change one clock earlier and don't bypass their
synchronizers (`h0`). There is no other condition. -/
theorem image_inputs_on_pins (h : Ready sm fw) (hl : Listens sm fw) {bypass : BitVec 32} (h0 : bypass &&& inputs (inputsOf sm fw) = 0) {acts : List Act}
    (nf : ∀ m w, .access (.force m w) ∉ acts) (s : List (Nat × BitVec 20)) :
    ∃ r, onBlock (fun c mem on => asRp2040 (Block.clock c mem on)) bypass sm fw acts (Rtl.Chip.later 1 (.stimulus s)) = some r ∧
      Plays (host (loadW sm fw ++ [switchOn (· = sm)]) acts) (.stimulus s) { r with env := .stimulus s } :=
  h.manual.inputs_on_pins (fun m a => (hl.1 m a).1) (fun m a => (hl.1 m a).2) h0 (loads_of_boots h.1.1 fun m => (h.1.2 m).1) h.2.2.2 nf
    (fun o ho => by
      obtain ⟨x, h1, h2⟩ := List.mem_flatMap.mp ho
      rw [(List.mem_replicate.mp h2).2]; exact hl.2 x h1)
    (BitVec.and_not_self _) s

/-- **A shipped image with autopush or autopull.** The session of `image_on_pins`, with any
accesses, for a block whose autopull does not wait (`promptClock`). The run of the block has to pass
its check on every clock and to be `steady`. -/
theorem image_prompt_on_pins (h : IsPio sm fw) (bypass : BitVec 32) (acts : List Act) (env : Env) {r : Trace}
    (hb : onBlock (fun c mem on => steady c mem on (promptClock c mem on)) bypass sm fw acts env = some r) :
    onBlock (fun c mem on => asRp2040 (promptClock c mem on)) bypass sm fw acts env = some r ∧ Plays (host (loadW sm fw ++ [switchOn (· = sm)]) acts) env r := by
  unfold onBlock at hb ⊢
  exact steady_on_pins (follows_prompt fun m => (h.2 m).2) prompt_gpios (loads_of_boots h.1 fun m => (h.2 m).1) acts env hb

end

/-! ## Which images -/

/-- Of the 20 shipped images 19 are for the RP2040. The other one uses the CRC unit. -/
theorem shipped_pio : ∀ sm : Fin 3, (allFirmware.filter fun x => ¬ IsPio sm x.2).map (·.1) = ["crc_stream"] := by decide +kernel

/-- Every shipped image other than `crc_stream` is for the RP2040. -/
theorem shipped_isPio (sm : Fin 3) {x : String × Firmware} (hx : x ∈ allFirmware) (hn : x.1 ≠ "crc_stream") : IsPio sm x.2 := by
  refine Decidable.by_contra fun h => hn ?_
  have h1 : x.1 ∈ (allFirmware.filter fun x => ¬ IsPio sm x.2).map (·.1) :=
    List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, decide_eq_true h⟩, rfl⟩
  rw [shipped_pio sm] at h1
  exact List.mem_singleton.mp h1

/-- Of the shipped images, exactly these five are `Ready`, on every machine. So `image_on_pins` is
about them. -/
theorem shipped_ready : ∀ sm : Fin 3,
    (allFirmware.filter fun x => Ready sm x.2).map (·.1) = ["uart_tx", "uart_rx", "spi_target", "usb_edge", "edges"] := by
  decide +kernel

/-- Of the shipped images, exactly these four are `Ready` and look only at inputs (`Listens`), on
every machine. So `image_inputs_on_pins` is about them. -/
theorem shipped_listens : ∀ sm : Fin 3,
    (allFirmware.filter fun x => Ready sm x.2 ∧ Listens sm x.2).map (·.1) = ["uart_tx", "uart_rx", "usb_edge", "edges"] := by
  decide +kernel

/-! ## Sessions with autopull or autopush -/

/-- The block passes the checks of `steady` and `promptClock` on every clock of the session `acts`
with the image `fw` on machine `sm`, when every pad is high. -/
def gets (sm : Fin 3) (fw : Firmware) (acts : List Act) : Bool :=
  let st := loaded sm fw
  let o := (Block.ofChip st).ports st.gpio
  (told st.gpio 0 (steady (configs st) st.imemFn (· = sm) (promptClock (configs st) st.imemFn (· = sm))) (later acts)
    ((Corollary.Lanes.expand (bootRuns (loadW sm fw))).length + 323) (.still (levelsAt st.gpio o (UartTx.idlePads o))) (.ofChip st) (.stimulus []) []).isSome

/-- If the block passes the checks of `gets` in this session, the Verilog does in it what the block
does. -/
theorem gets_on_pins {sm : Fin 3} {fw : Firmware} (h : IsPio sm fw) {acts : List Act} (hg : gets sm fw acts = true) :
    ∃ r, onBlock (fun c mem on => asRp2040 (promptClock c mem on)) 0 sm fw acts (.stimulus []) = some r ∧
      Plays (host (loadW sm fw ++ [switchOn (· = sm)]) acts) (.stimulus []) r := by
  unfold gets at hg
  dsimp only at hg
  rw [← onBoard_told (s := []) rfl, Option.isSome_map] at hg
  obtain ⟨r, hb⟩ := Option.isSome_iff_exists.mp hg
  exact ⟨r, image_prompt_on_pins h 0 acts (.stimulus []) hb⟩

/-- The host writes the word `5A3C96F1` to the TX FIFO of machine 0, waits for 100 clocks and reads
the RX FIFO. -/
def oneWord : List Act := [.access (.push 0 0x5A3C96F1), .rest 100, .access (.pop 0)]

section
-- the kernel runs a session of 755 clocks for each image
set_option maxHeartbeats 0

/-- The block passes the checks of `gets` with the image `spi_cpha0`, in the session `oneWord`. -/
theorem gets_spi : ∀ x ∈ allFirmware, x.1 = "spi_cpha0" → gets 0 x.2 oneWord = true := by decide +kernel
/-- The block passes the checks of `gets` with the image `ws2812`, in the session `oneWord`. -/
theorem gets_ws2812 : ∀ x ∈ allFirmware, x.1 = "ws2812" → gets 0 x.2 oneWord = true := by decide +kernel
/-- The block passes the checks of `gets` with the image `jtag`, in the session `oneWord`. -/
theorem gets_jtag : ∀ x ∈ allFirmware, x.1 = "jtag" → gets 0 x.2 oneWord = true := by decide +kernel

end

/-- **A session with images that use autopull or autopush.** The host loads the image on machine 0,
switches it on and does `oneWord`, and every pad is high. The block passes the checks of
`promptClock` and `steady` on every clock, so the Verilog does what the RP2040 does but for its wait
for autopull. -/
theorem shipped_on_pins : ∀ x ∈ allFirmware, x.1 ∈ ["spi_cpha0", "ws2812", "jtag"] →
    ∃ r, onBlock (fun c mem on => asRp2040 (promptClock c mem on)) 0 0 x.2 oneWord (.stimulus []) = some r ∧
      Plays (host (loadW 0 x.2 ++ [switchOn (· = 0)]) oneWord) (.stimulus []) r := by
  intro x hx hn
  have key : x.1 ≠ "crc_stream" ∧ gets 0 x.2 oneWord = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with h | h | h
    · exact ⟨by simp [h], gets_spi x hx h⟩
    · exact ⟨by simp [h], gets_ws2812 x hx h⟩
    · exact ⟨by simp [h], gets_jtag x hx h⟩
  exact gets_on_pins (shipped_isPio 0 hx key.1) key.2
end Pio
