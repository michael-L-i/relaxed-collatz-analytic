# Relaxed Collatz reachability in Lean

Verified on 29 December 2026 with Lean 4.36.0 and Mathlib v4.36.0.

[Coverage.lean](RelaxedCollatz/Coverage.lean) proves the original statement in [Basic.lean](RelaxedCollatz/Basic.lean).

```lean
theorem RelaxedCollatz.relaxedCoverage : RelaxedCollatz.RelaxedCoverage
-- The definition unfolds to ∀ n : ℕ, 0 < n → RelaxedCollatz.Reach n.
```

Starting from 1, one may double or move from x to (x − 1)/3 when the result is a positive integer. The quotient may have either parity. [Target.lean](Attempts/Target.lean) also gives the conclusion as `pathFromOne`, a finite sequence of precisely these moves. In the opposite direction, `relaxedPath` permits tripling and adding one at either parity and halving an even number. It reaches any target prime to three. The ordinary Collatz conjecture, which prescribes halving at every even input, is a separate question.

## Reproduce

Run from the directory containing `lakefile.toml`. With elan installed, use the pinned toolchain and dependencies.

```sh
lake exe cache get
lake build
./scripts/verify_coverage.sh
./scripts/verify_direct.sh
./scripts/verify_general.sh
```

The first script checks the expanded statement, exports the proof and its dependencies, replays them in an empty Lean kernel environment and checks the same export with Nanoda. It requires `leanexport`, `leanchecker` and `nanoda_bin`, which were present in the toolchain used for verification. The separate [Nanoda configuration](scripts/coverage-nanoda.json) rejects any axiom outside the three listed below. [coverage.txt](../checks/coverage.txt) records the checker output. The temporary export takes about 280 MiB. The source package excludes the Mathlib cache and compiled objects.

The second script checks [Direct.lean](RelaxedCollatz/Direct.lean) against [TrustedMoves.lean](RelaxedCollatz/TrustedMoves.lean). The latter imports only Mathlib and states the forward problem using natural-number operations directly. A step between positive integers x and y requires either y = 3x + 1 or x = y + y. The proof establishes the existence of a finite path to 1.

The third script checks the general target theorem `relaxedPath`, prints the move relation and both estimate statements, and replays the general proof in both checkers. See [all three outputs](../checks/).

The coverage theorem has no parameters. Its axiom report is `[propext, Classical.choice, Quot.sound]`. Nanoda 0.4.17 checked 45,850 declarations in the exported dependency closure and printed the original constructors and theorem. These checks establish formal validity for the stated moves. They do not establish priority or peer review.

## Proof map

Fix a target m prime to three. Call a positive integer a failure if it cannot reach m by the forward moves. For any set S write H(S,X) for the sum of 1/n over its members from 1 through X. The [reduction](Attempts/hole35/RelaxedReduction.lean) combines two estimates.

1. The set F of failures satisfies H(F,X) < ε log X for every ε > 0 once X is sufficiently large.
2. If x fails, every y that maps to x under repeated applications of the [auxiliary map](Attempts/hole35/ReverseDensity.lean) fails too. Its three rules are R(3t) = 4t, R(3t+1) = t and R(3t+2) = 2t+1. For the set A of such ancestors of x there is a constant c > 0 with H(A,X) ≥ c log X for all sufficiently large X.

Taking ε = c gives a contradiction since A is contained in F. This rules out even one failed start. Taking m = 1 and reversing the moves gives the stated reachability theorem.

| Input | Derivation |
| --- | --- |
| `Sparse.OrdinaryLower` | [CoinRetainProof](Attempts/hole35/CoinRetainProof.lean) obtains a positive lower bound on one ternary residue class at every refinement. [CoinStop](Attempts/hole35/CoinStop.lean) stops a fair coin string at its kth one, groups the gaps into inverse exponents and bounds the multiplicity of completions. [CoinBridge](Attempts/hole35/CoinBridge.lean) and [OrdinaryTransfer](Attempts/hole35/OrdinaryTransfer.lean) yield the ordinary predecessor estimate. |
| `ReverseWord.WordBound` | [RetainProof](Attempts/hole35/RetainProof.lean) uses [uniform cut bounds](Attempts/hole35/RetainGrowth.lean), [retained mass](Attempts/hole35/RetainMass.lean) and [summable changes of the tables](Attempts/hole35/MixIncrement.lean). [ReverseAbundance](Attempts/hole35/ReverseAbundance.lean) turns this into sufficiently many distinct predecessors under the second map. |

Both estimates use Fourier cancellation. [PairCertificate](Attempts/hole35/PairCertificate.lean) and [CoinCertificate](Attempts/hole35/CoinCertificate.lean) work by induction on the number of remaining pairs. A separate exponential error covers paths that run out of steps. [PairDecay](Attempts/hole35/PairDecay.lean) and [CoinDecay](Attempts/hole35/CoinDecay.lean) give arbitrary polynomial decay in the precision. [MixPower](Attempts/hole35/MixPower.lean) and [CoinMean](Attempts/hole35/CoinMean.lean) sum the errors between adjacent precisions.

The formal construction uses finite residue tables. For the binary estimate the block at index j has length 64(j+1) and retained costs from 32(j+1) through 96(j+1). For the ternary estimate the block has 500(j+1) fair coin tosses and at most 300(j+1) ones. Each family retains at least half the original mass at every stage. The formal proof uses its own ternary cancellation argument and requires no analytic theorem supplied as an extra axiom.

## Checked deductions

* Given OrdinaryLower, the Sparse files prove summability of switches, the multiples-of-128 comparison, the transfer through powers of three, harmonic balance and summable binary and ternary child disagreements. [NaturalDensity](Attempts/hole35/NaturalDensity.lean) proves the ordinary counting proportion of relaxed failures tends to zero. The entry point also proves the reciprocal-sum estimate SparseFailures.
* The final density argument replaces the limiting-label argument in the earlier paper with finite interval comparisons. A thin set of disagreements has arbitrarily small tail mass. [TreeBand](Attempts/hole35/TreeBand.lean) finds a parent whose descendants agree with it on more than 15/16 of every level. One binary parent propagates a positive share of successes to all later bands. If failures have a positive share on arbitrarily high bands, then on one band there are both a good binary parent and a bad ternary parent with this property. [PowerRatio](Attempts/hole35/PowerRatio.lean) aligns two descendant intervals and [TreeConflict](Attempts/hole35/TreeConflict.lean) derives incompatible counts on their overlap.
* Given WordBound, [ReverseSteer](Attempts/hole35/ReverseSteer.lean) reaches the required residue with a nonperiodic predecessor. [ReverseAbundance](Attempts/hole35/ReverseAbundance.lean) sums the distinct sources over alternate levels to avoid overlap from the extra bit. This yields AbundantAncestors and closes the contradiction.
