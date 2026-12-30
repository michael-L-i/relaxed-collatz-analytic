# Guide to the proof

[Manuscript](relaxed-collatz.pdf) · [Build instructions](lean/README.md) · [Checker outputs](checks/)

## Statements

| Declaration | Meaning |
| --- | --- |
| [RelaxedCollatz.relaxedPath](lean/RelaxedCollatz/Coverage.lean) | From any positive start one can reach every positive target coprime to three. The Lean relation also permits zero as a start. |
| [RelaxedCollatz.relaxedCoverage](lean/RelaxedCollatz/Coverage.lean) | Starting at 1, doubling and exact positive division of $x-1$ by three generate every positive integer. |
| [RelaxedCollatz.pathFromOne](lean/Attempts/Target.lean) | A finite sequence of the reverse moves exists for every positive endpoint. |
| [Independent.checked](lean/RelaxedCollatz/Direct.lean) | The forward formulation for target 1, with [moves defined separately](lean/RelaxedCollatz/TrustedMoves.lean) using explicit natural-number operations. |

## Paper to Lean

The numbered sections below follow the manuscript. Most Lean modules retain their research directory, `Attempts/hole35`, so that imports and names remain stable.

| Section | Paper source | Main formal ingredients |
| --- | --- | --- |
| 1 | [Two predecessor estimates](paper/main.tex) | [Reduction](lean/Attempts/hole35/RelaxedReduction.lean), [contradiction](lean/Attempts/hole35/ReverseDensity.lean) |
| 2 | [Sparsity](paper/sparse.tex) | [Ordinary switches](lean/Attempts/hole35/SparseSwitch.lean), [harmonic balance](lean/Attempts/hole35/SparseBalance.lean), [interval overlap](lean/Attempts/hole35/TreeConflict.lean) |
| 3 | [Affine laws](paper/laws.tex) | [Reverse words](lean/Attempts/hole35/ReverseWords.lean), [coin words](lean/Attempts/hole35/CoinWords.lean) |
| 4 | [Fourier decay](paper/decay.tex) | [Binary cancellation](lean/Attempts/hole35/PairCertificate.lean), [ternary cancellation](lean/Attempts/hole35/CoinCertificate.lean) |
| 5 | [Mixing and a positive class](paper/mixing.tex) | [Binary mixing](lean/Attempts/hole35/MixPower.lean), [ternary mixing](lean/Attempts/hole35/CoinMean.lean), [retained words](lean/Attempts/hole35/RetainProof.lean), [coin density](lean/Attempts/hole35/CoinRetainProof.lean) |
| 6 | [Counting](paper/trees.tex) | [Stopping at the kth one](lean/Attempts/hole35/CoinStop.lean), [ordinary transfer](lean/Attempts/hole35/OrdinaryTransfer.lean), [reverse abundance](lean/Attempts/hole35/ReverseAbundance.lean) |
| 7 | [Formal verification](paper/verification.tex) | [Coverage script](lean/scripts/verify_coverage.sh), [forward script](lean/scripts/verify_direct.sh), [general script](lean/scripts/verify_general.sh) |

The paper takes limits to streamline the argument. The formal proof uses finite-depth error bounds and comparisons of finite residue tables. The ternary steering step is applied to integer predecessors in Lean and to the probability law in the paper.
