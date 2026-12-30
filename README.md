# An analytic proof of relaxed Collatz reachability

**[Paper · 7 pages](relaxed-collatz.pdf)** &nbsp; · &nbsp; [Proof map](CONTENTS.md) &nbsp; · &nbsp; [Lean statements](lean/RelaxedCollatz/Coverage.lean) &nbsp; · &nbsp; [Verification records](checks/)

In the relaxed Collatz problem, you can always replace $x$ by $3x+1$. If $x$ is even, you can also halve it. [Max Alekseyev asked](https://mathoverflow.net/q/216358) whether every positive integer has a finite path to 1.

> **Theorem.** Every positive integer has a finite path to every positive integer coprime to three.

For example, $1 \to 4 \to 2 \to 7$ uses the extra freedom at 2. The ordinary Collatz rule would force the last step back to 1. Whether every ordinary trajectory reaches 1 remains open.

## How the proof works

Fix a target and call a starting integer a failure if no legal path reaches that target. The proof compares two inverse trees using the sum of reciprocal weights $1/n$ up to $X$.

1. **Ordinary predecessors.** The sum over all failures grows more slowly than $\log X$.
2. **Predecessors under an auxiliary map.** A single failure would force a family of failures whose sum grows at least as fast as a positive constant times $\log X$.

The estimates are incompatible unless there are no failures. A common Fourier argument for binary and ternary affine maps supplies the two estimates. The [section guide](CONTENTS.md) pairs each part of the paper with the corresponding Lean modules.

## Machine verification

Lean 4.36.0 and Nanoda 0.4.17 accepted all three exports. Each uses only `propext`, `Classical.choice` and `Quot.sound`.

| Statement | Lean declaration | Checker output |
| --- | --- | --- |
| Any target coprime to three | [relaxedPath](lean/RelaxedCollatz/Coverage.lean) | [General](checks/general.txt) |
| Every positive integer reachable from 1 by reversed moves | [relaxedCoverage](lean/RelaxedCollatz/Coverage.lean) | [Coverage](checks/coverage.txt) |
| A finite forward path to 1, with the moves defined separately | [Independent.checked](lean/RelaxedCollatz/Direct.lean) | [Direct](checks/direct.txt) |

### Reproduce locally

With [elan](https://github.com/leanprover/elan) and Make installed, run from the repository root.

```sh
(cd lean && lake exe cache get)
make proof
```

Run `make verify` to export and replay the proofs using the [checker tools](lean/README.md). Run `make paper` to rebuild the PDF from the [LaTeX source](paper/main.tex) with latexmk, pdfLaTeX and the NewTX fonts.

## Context

An [earlier manuscript and Lean repository](https://github.com/Leeham06972452/relaxed-collatz-conjecture) treats the same theorem using a finite covering certificate. This project presents an analytic proof and makes no claim of priority.

This is a working manuscript. AI systems assisted with mathematical development, formalization, writing and review. The machine checks apply to the formal statements. The manuscript has not undergone journal peer review.
