# The theorems in a second proof checker

Lean checks the proofs, but what if there’s a bug in Lean’s kernel? I wanted a second check. [AnTT](https://github.com/anthropics/rattle) uses a different type theory and has two kernels of its own. Here’s what happened when we translated the compiled Lean libraries and ran both.

**Both AnTT kernels accepted all 1,888 written theorems.** There are two caveats. Like Lean, AnTT takes the `bv_decide` certificates as axioms. 377 theorems depend on them. For 61 steps, the translation used alternative Lean proofs. 187 theorems depend on at least one of those steps.

AnTT is a research preview, and we had to patch its translator. "What a pass says" below has what follows from all this
and what doesn't.

## The counts

| library | written | accepted by both kernels | left out | on certificates | on another proof |
|---|---:|---:|---:|---:|---:|
| the model (`lean/Corollary/`) | 619 | 619 | 0 | 0 | 5 |
| two UART theorems again (`lean/KernelProofs.lean`) | 2 | 2 | 0 | 0 | 0 |
| the RTL proof (`lean/Rtl/`, `lean/RtlPins.lean`) | 681 | 681 | 0 | 322 | 117 |
| drawings (`lean/Wave/`) | 361 | 361 | 0 | 32 | 38 |
| PIO programs (`lean/Pio/`) | 225 | 225 | 0 | 23 | 27 |
| all | 1,888 | 1,888 | 0 | 377 | 187 |

"Written" are the theorems in the sources, as [`docs/VERIFICATION.md`](VERIFICATION.md) counts them.
`tools/antt/results.tsv` has a line for each. "On certificates" and "on another proof" are explained below. Lean
generates 8,433 more, for structures, for equations and for parts of proofs. Of these, 8,210 have passed as well, 220
are proofs in fields of structures, which are fields in AnTT too and no theorems of their own, and three are left out.

What is among the 1,888?

* the theorems about runs of any length, such as `uart_tx_stream`, `pins_crc_stream`, `uart_rx_stream` and
  `every_waveform`;
* the instruction set and the pioasm table;
* every protocol theorem of the model;
* for the RTL `full_run_reset`, `frame_eq`, `session_run` and every theorem that starts at the pins of the chip
  (`pins_...`).

## What was run

AnTT is the repository `anthropics/rattle` at its first release (commit 3237c149), with the tools in
`antt/mathlib/tools` that its authors wrote for Mathlib. A run has four steps.

1. A small Lean program reads the compiled `.olean` files and writes out the theorems with all that they use, down to
   Lean's own library. For the whole RTL proof that is 22,797 definitions and theorems.
2. The translator, a Rust program, writes each of them as a definition of AnTT with its type and its body: the statement
   and the proof. Some need more than one, so for the RTL proof there are 26,881.
3. `antt` checks these files. What it refuses is left out, with everything that uses it. Nothing takes its place.
4. `antt-core` takes the checked files and checks everything in them twice more from an empty start, first with the
   kernel that `antt` itself uses and then with AnTT's second, slower one. It has none of the code that reads source
   text.

A theorem counts as accepted if both kernels accept it with all that it rests on, in a run that ends with `PASSED`.

As a test we changed the last digit of the CRC-32 value 0xCBF43926 in the translated file, in the statement and in the
proof. AnTT refused the step of that proof which computes the value, and nothing else.

## The certificates of `bv_decide`

258 steps of the RTL proof are by `bv_decide`, Lean's tactic for questions about bits. It asks a SAT solver, a program
that searches for values that make a formula true, for a counterexample. The solver finds a refutation (there is none),
a checker written in Lean reads this certificate, and Lean runs the checker as compiled code. What that leaves in Lean
is an axiom for each certificate, which says `verifyBVExpr formula certificate = true`.
([`docs/VERIFICATION.md`](VERIFICATION.md) counts them.)

AnTT's translator knows the three axioms of Lean's logic and refuses any other. So as it comes it leaves out all that
rests on a certificate: 323 of the 681 written theorems of the RTL proof, 32 of 361 in `Wave` and 23 of 225 in `Pio`.
The model has none.

With our patch these axioms, and no others, become axioms in AnTT. The certificate, a text of up to 10 MB, becomes a
constant that has no value, so what AnTT assumes is a bit less than what Lean does: that the checker accepts *some* text
for this formula. **AnTT doesn't check the certificates again.** It couldn't: the function that parses them is `partial`
in Lean, and such a function has no definition that a proof could compute with.

What AnTT does check is all that is around them: Lean's proof that a formula with an accepted certificate has no
solution, the step from each goal to its formula, and everything that is built on it.

At the end of a run `antt-core` lists all that has no proof, with its statement (`statements/axioms.txt` in the folder
of the run). For the RTL proof that is 257 of these axioms with their 257 certificates, and three axioms of AnTT's own
(see "What a pass says"). The 258th isn't needed, as the next section explains.

## Other proofs

For 61 steps AnTT got another Lean proof than the library's, from `tools/antt/Split.lean`: one lemma, five rows of the
pioasm table and 55 evaluations inside proofs. Lean's kernel checks that file too, the program of step 1 compares the
statements, and the library stays as it is.

* `Rtl.Chip.view_eq` is one of the 258 steps by `bv_decide`, and AnTT's second kernel needs more than 8 GiB for its
  proof. The other one goes by the laws of `&&&` and needs no certificate.
* The 55 evaluations compare two whole states of the chip, such as the one after a load over SPI with the state that a
  theorem starts from. The five rows compare what our assembler gives with the output of pioasm. `decide` does this with
  the test for equality that Lean derives for a structure. That test casts along an equality after each field (it moves
  a value from one type to an equal one), and where the equality is about a number of 4,096 or more, AnTT's kernels
  compute the rest again under the cast (see "The patch"). For a load, every register write makes that 3.5 times as
  long, and there are up to 38. The other proofs are the same evaluations with a test that compares one field after the
  other.

154 of the 1,888 theorems rest on the other proof of `view_eq` and 114 on at least one of the 60 evaluations.
`results.tsv` says which.

## What is left out

No theorem that is written in the sources. Only three generated ones about `Draw.Image`, a record of the drawing
program, have no translation (`mk.inj`, `mk.injEq` and `mk.sizeOf_spec`). It has a field of type `Lean.Json`, a type
whose values contain lists of further ones (a nested inductive type), and the translator doesn't support those.

The runs cover the libraries and `lean/Draw.lean`. They don't cover `lean/Main.lean`, the `corollary` program, which has
no written theorem, or the theorems that the tools write for a single program or drawing (`tools/pio_random/`,
`tools/draw/`).

## What a pass says

Lean and AnTT have different rules, and their kernels were written separately. So a theorem that has passed both doesn't
hang on a bug in Lean's kernel alone. For the protocol theorems that is above all the step in which Lean's kernel
computes runs of the chip, up to 65,536 of them at once, packed into large natural numbers.

What it doesn't say:

* **Translation.** We haven’t proved that each translated statement means the same thing in Lean and AnTT. Checking the translated proof gives us some confidence, but the translator handles both the statement and the proof.
* **Independence.** AnTT’s second kernel comes from the first. Its docs call `antt-core` "a second check, though not an independent one". They mention an unpublished Lean soundness proof that excludes axioms.
* **Arithmetic.** Both AnTT kernels use Rust’s `num-bigint` for numerals. Lean uses GMP.
* **Certificates.** The SAT certificates still enter as axioms.
* **Hardware.** A second kernel can’t tell me if I wrote the right spec or if Yosys read `src/` correctly. The [other assumptions](VERIFICATION.md) still apply.

AnTT has three axioms of its own in these runs: excluded middle (a statement is true or it is false), a choice function,
and the axiom that proves that there is one. Its authors expect them to agree with its rules, and say that no published
result shows it.

## The patch

`tools/antt/translator.patch` changes 20 files of AnTT's tools. It lets through the axioms of `bv_decide`, and all else
that it changes is about how proofs are written. AnTT checks these, and the small library that they are written against,
in every run. A statement is written as before, except that three operations on numbers have another definition (the
fifth point).

* **Runs of the chip are left to AnTT's kernels.** The translator evaluated each closed computation itself, before AnTT
  did it again, and for the runs of the model that took minutes and tens of gigabytes. Now it writes down that the two
  sides are equal and leaves the computing to AnTT. If the sides differ, AnTT refuses the theorem.
* **The axioms of `bv_decide`** are taken over as described above. The translator takes an axiom only if its statement
  has that form.
* **Other proofs** are taken from a second module. A theorem `Split.X` there stands in for the proof of `X`, if the two
  statements are equal.
* **Large numbers are no longer counted.** In the library, the proof that two equal numerals are the same went from zero
  up to the number in single steps. It is computed whenever two states of the chip are compared. The assembler's idiom
  `jmp x--` leaves 4,294,967,295 in X. From 4,096 on, the proof now takes no steps, at the price that a cast along it
  stays where it is.
* **`Nat.land`, `Nat.lor` and `Nat.xor`** compute on numerals as fast as addition does, with proofs that they obey
  Lean's equations.
* **Locally irreducible definitions.** Lean checks some proofs with `runCollect`, `ChipState.step` and a few more marked
  irreducible in their file only, and compiled Lean doesn't record that. Seven theorems, one of them generated, need it
  in AnTT too. `tools/antt/groups.tsv` names them and the definitions.

## Run it

You need a checkout of AnTT, built as its README says (Linux, a Rust toolchain, about 15 minutes), Python 3.10 or later,
and this repository with `lean/` built.

```
git clone https://github.com/anthropics/rattle ../rattle
(cd ../rattle/antt && git checkout 3237c149 && cargo build --release -p antt -p antt-core)
(cd lean && lake build Corollary corollary KernelProofs Rtl RtlPins Wave Pio draw)
export ANTT=../rattle/antt
tools/antt/run.sh ../antt-work quick     # one module, to see that all is in place
tools/antt/run.sh ../antt-work           # everything
tools/antt/report.py ../antt-work        # what became of each theorem
```

`run.sh` copies AnTT's tools, applies the patch to the copy, and writes only below the folder that you name. It takes
four threads and allows each task 8 GiB (`JOBS`, `TASK_MEMORY`). `tools/antt/groups.tsv` has the runs:

| run | theorems | definitions accepted | time | memory |
|---|---|---:|---:|---:|
| `quick` | one module, to try the script | 6,716 of 6,716 | 8 min | 4.9 GB |
| `model` | the model and `KernelProofs` | 11,922 of 11,933 | 38 min | 23.5 GB |
| `model2` | the 11 that `model` leaves out | 5,934 of 5,934 | 4 min | 4.8 GB |
| `rtl` | the RTL proof | 26,879 of 26,881 | 20 min | 20.9 GB |
| `rtl2` | the two that `rtl` leaves out, about the CAN acknowledge | 22,712 of 22,712 | 11 min | 9.2 GB |
| `wave` | `Wave`, `Draw` and `Pio` | 27,743 of 27,770 | 8 min | 9.5 GB |

The times are from a machine that did other work too. What `model` and `rtl` leave out needs the last point of "The
patch" or another proof, and has it in `model2` and `rtl2`. The 27 that are missing in `wave` are `Lean.Json`,
`Draw.Image` and what belongs to them.
