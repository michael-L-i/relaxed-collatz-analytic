import Attempts.hole35.StairMemberLight

/-!
# Track `hole35`, round 409 (ledger A933): the descent bases are exactly the one-sided best approximants of log₂ 3

Paper: notes §1893–§1896.  A staircase step `(j, k)` (`2^j < 3^k`) applies at `(a, v)` only if its target
`(a − j, v − k)` is admissible.

* `step_needs_better_approx` : if `3^(v−k) ≥ 2^(a+1−j)` (target admissible, strict form), `k ≤ v`, `j ≤ a + 1`, then
  `3^k · 2^(a+1) ≤ 3^v · 2^j` — the step approximates `log₂ 3` from below at least as well as `(a + 1, v)` itself.
Hence if `(a + 1)/v` is a one-sided best lower approximant of `log₂ 3` (a lower convergent or semiconvergent), NO step
with `k < v` applies: these `a` are irreducible for the staircase descent whatever staircases exist.  Computed (A933):
for tight `a ≤ 1200` the irreducible set is exactly `{5} ∪ {p − 1 : p/q best lower approximant} = {5, 10, 18, 83, 568,
1053}` (the case `5` is the small exception carrying the hole `9`).
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem step_needs_better_approx {a v j k : Nat} (hkv : k ≤ v) (hja : j ≤ a + 1)
    (hadm : 2 ^ (a + 1 - j) ≤ 3 ^ (v - k)) : 3 ^ k * 2 ^ (a + 1) ≤ 3 ^ v * 2 ^ j := by
  have e1 : 3 ^ v = 3 ^ k * 3 ^ (v - k) := by rw [← Nat.pow_add]; congr 1; omega
  have e2 : 2 ^ (a + 1) = 2 ^ (a + 1 - j) * 2 ^ j := by rw [← Nat.pow_add]; congr 1; omega
  rw [e1, e2]
  calc 3 ^ k * (2 ^ (a + 1 - j) * 2 ^ j) = (3 ^ k * 2 ^ (a + 1 - j)) * 2 ^ j := by ring
    _ ≤ (3 ^ k * 3 ^ (v - k)) * 2 ^ j := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hadm)

/-- Control: at `a = 83` (`v = 53`, `(84, 53)` a lower convergent), the step `(19, 12)` would need
`3^12 · 2^84 ≤ 3^53 · 2^19`, which is false. -/
example : ¬ (3 ^ 12 * 2 ^ 84 ≤ 3 ^ 53 * 2 ^ 19) := by decide

#print axioms step_needs_better_approx

end RelaxedCollatz.Hole35Light
