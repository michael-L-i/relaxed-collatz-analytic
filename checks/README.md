# Verification record

The repository was built with Lean 4.36.0 and Mathlib v4.36.0. Each script exports the indicated theorem with its dependencies. Lean replays the export in an empty kernel environment, then Nanoda 0.4.17 checks the same export with a strict axiom allowlist.

| Export | Scope | Declarations checked | Output |
| --- | --- | ---: | --- |
| `RelaxedCollatz.relaxedPath` | Every target coprime to three | 45,834 | [General](general.txt) |
| `RelaxedCollatz.relaxedCoverage` | Reverse reachability from 1 | 45,850 | [Coverage](coverage.txt) |
| `Independent.checked` | Positive forward paths to 1 | 45,860 | [Direct](direct.txt) |

The counts overlap. Each row includes its own dependency closure. All three passed. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The underscore in a printed theorem body is Nanoda’s display setting. The proof terms are checked in full.

Run `make verify` at the repository root to regenerate the checks. The exports are temporary and excluded from Git.

## Manuscript review

Claude Opus 5.6 reviewed the manuscript and selected Lean interfaces. GPT-6.3 Astra with extra-high reasoning effort separately reviewed the manuscript against the Lean sources. Revisions clarified the dark-return estimate, interval overlap, signed smoothing bound, uniform constant in the ordinary estimate, and differences between finite Lean tables and the paper’s limiting argument. The general-target export and forward statement check were added to the verification workflow.

These reviews are distinct from the kernel checks and from human peer review.
