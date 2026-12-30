import Attempts.hole35.MinScaleZeroLight

/-!
# Track `hole35`, round 459 (ledger A983): appending the (3,2) staircase — MinScale′ propagates from deep near-ties

Paper: notes §2037–§2040.  Minimal-defect staircases share prefixes: `(25,16)` = `(22,14)` shifted by 2 followed by `[0,0]`.

* `compose32` : a staircase `cOf e₁ = 2^(s₁)·(3^(k₁) − 2^(j₁))`, `s₁ ≤ 5`, gives the staircase
  `e₁.map (· + (5 − s₁)) ++ [0, 0]` with `cOf = 4·(3^(k₁+2) − 2^(j₁+3))` (scale `4`, length `k₁ + 2`).
When `3^k/2^j ∈ [8/7, 4/3)` the minimal scale is exactly `2` (`2D < B_k ≤ 4D`), and the base `(j−3, k−2)` then has ratio
`≥ 64/63`, i.e. minimal scale `≤ 5`: **MinScale′ at every near-tie with ratio `≥ 8/7` follows from a staircase at
`(j − 3, k − 2)`**; iterating, MinScale′ reduces to the deep near-ties (ratio `< 8/7`), which contain every best
approximant after `(3,2)`.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem compose32 {e : List Nat} {s j k : Nat} (hp : e.Pairwise (· ≥ ·)) (hlen : e.length = k) (hs : s ≤ 5)
    (hjk : 2 ^ j ≤ 3 ^ k) (hc : cOf e = 2 ^ s * (3 ^ k - 2 ^ j)) :
    (e.map (· + (5 - s)) ++ [0, 0]).Pairwise (· ≥ ·) ∧ (e.map (· + (5 - s)) ++ [0, 0]).length = k + 2 ∧
      cOf (e.map (· + (5 - s)) ++ [0, 0]) = 4 * (3 ^ (k + 2) - 2 ^ (j + 3)) := by
  refine ⟨?_, by simp [hlen], ?_⟩
  · rw [List.pairwise_append]
    refine ⟨hp.map _ (fun a b h => by omega), by simp, ?_⟩
    intro x _ y hy; simp at hy; omega
  · rw [cOf_append, cOf_map_add, hc, List.length_map, hlen]
    have e5 : 2 ^ (5 - s) * 2 ^ s = 32 := by rw [← Nat.pow_add, show 5 - s + s = 5 by omega]
    have h00 : cOf [0, 0] = 4 := by decide
    rw [h00, ← mul_assoc, e5]
    rw [Nat.pow_add, Nat.pow_add, Nat.mul_sub, Nat.mul_sub]
    have h1 : 32 * 2 ^ j ≤ 32 * 3 ^ k := Nat.mul_le_mul_left _ hjk
    have h2 : 4 * (2 ^ j * 2 ^ 3) ≤ 4 * (3 ^ k * 3 ^ 2) := by
      have : 2 ^ j * 2 ^ 3 ≤ 3 ^ k * 3 ^ 2 := Nat.mul_le_mul hjk (by norm_num)
      omega
    norm_num at h2 ⊢
    omega

#print axioms compose32

end RelaxedCollatz.Hole35Light
