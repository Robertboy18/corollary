# How I used AI

I’m not a chip design expert. When I came across Jane Street’s protocol emulator challenge, I figured I’d give it a shot and see how far I could get with Lean. A good chunk of this project was me watching YouTube videos, asking my EE friends for help and figuring things out as I went :)

My background is in formal verification, so the part that got me interested was how concrete the problem seemed. Say I want to send a byte over UART. I can draw exactly what I expect to see on the wire. Can I prove that’s what comes out of the chip for *every* byte? And if I do that in Lean, how do I know I’ve proved something about the Verilog I’m submitting?

## What I worked on

I picked the design, decided how much space to use on Tiny Tapeout, how many state machines to include and what belonged in hardware. I also directed each round of development, decided when to stop changing the Verilog and asked for independent reviews of the implementation and the claims we were making.

One decision that probably sounds tiny if you do this for a living was whether to go with three state machines or four. The cells in the three-machine design only take up 42% of the available area. You’d think there’d be plenty of room for a fourth. Turns out we couldn’t route all the wires. I’ve written up [what happened with the fourth machine](DESIGN.md#how-many-machines) and why I went with three.

## Where the agents came in

I used **Claude Code** pretty heavily. It wrote the Lean model and proofs, the SystemVerilog, the original firmware, the tests, the tools and the first versions of the docs. It also ran the tools that turn the Verilog into a physical layout. Of the 20 programs that ship with Corollary, eleven are [ports](../THIRD_PARTY_NOTICES.md) and one more builds on a port.

I used **Codex** for independent reviews, fixes, regression tests and later for editing the docs and comments. In one round I gave Claude Code and Codex the same review instructions and had them go through the repo separately. You can see [both sets of findings](ISSUES.md), including what’s still open.

I also asked Claude Code to come up with ideas for what else we could do with the hardware we already had. Two of those became the [waveform tool](DRAWINGS.md) and the [comparison with PIO programs from GitHub](PIO_PROGRAMS.md).

## What the reviews actually caught

The first Codex review found four places where the Verilog disagreed with the Lean model. It also found a test that could pass even if the last SPI transaction never finished. So we had bugs in both the chip and the code we were using to check it.

The one I find most interesting is the waveform proof. An early version proved that the program matched the tool’s *copy* of your drawing. But what if the tool misread the drawing in the first place? Now the generated Lean file includes the text you typed, and Lean parses it itself.

There’s also [an SPI issue that’s still open](ISSUES.md). If a transaction goes past 64 clocks, the counter can wrap and the chip can interpret more bits as a second command. The fix passed the RTL tests, but the new layouts failed timing or slew checks. I kept the existing RTL. The driver sends 40 clocks per transaction.

## What I’d love feedback on

Claude Code wrote the [proof connecting the Lean model to the Verilog](RTL_PROOF.md), and Codex checked the claims against the actual theorem statements. I also wanted to see if another proof assistant could check the work. Both [AnTT kernels](ANTT.md) accepted all 1,888 written theorems, with some caveats. The translation used alternative Lean proofs for 61 steps and treated SAT certificates as axioms.

You can [rerun the checks](BUILDING.md) and see [what each one covers](VERIFICATION.md). So far the chip has only run in simulation.

The part I’d especially love a second opinion on is the spec itself. Lean can check the proof, but did I ask it to prove the right thing? If you work on hardware and see something I’ve misunderstood, please open an issue or reach out :)
