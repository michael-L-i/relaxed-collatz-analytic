import Attempts.hole35.TightDigitLight

/-!
# Track `hole35`, round 404 (ledger A928): a self-similar recursion for SHARP-HIT — `M(a, v)` from `M(a − 3, v − 2)`

Paper: notes §1873–§1876.  With `2M + 2^(a+1) = 3^v + 1` (`M = M(a, v)`) and `2M' + 2^(a−2) = 3^(v−2) + 1`
(`M' = M(a − 3, v − 2)`): `M = 9M' + 2^(a−3) − 4 = 3(3M' + 2^(a−5) − 1) + 2^(a−5) − 1` — the digits `(a−5, a−5)` followed
by `M'` (`2^3 ≈ 3^2`).  If `M' + 1 < 2^(a−4)` (which is exactly tightness of `a − 3`), all digits of `M'` are `≤ a − 5`
(`top_le`), so

* `sharp_recursion` : `M' ∈ A` ⟹ `M ∈ A`, i.e. **`MR(a, v) ⟸ MR(a − 3, v − 2)`** whenever `(a − 3, v − 2)` is a tight
  admissible step.  Along such chains `r'` is multiplied by `8/9` per step, so every tight step reduces to a chain
  BOTTOM with `r' ∈ [2, 2.25)`.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem sharp_recursion {a v M M' c : Nat} (ha : 5 ≤ a) (hv : 2 ≤ v) (hM : 2 * M + 2 ^ (a + 1) = 3 ^ v + 1)
    (hM' : 2 * M' + 2 ^ (a - 2) = 3 ^ (v - 2) + 1) (hsmall : M' + 1 < 2 ^ (a - 4)) (hA : InA c M') :
    ∃ c, InA c M := by
  -- M' has all digits ≤ a − 5
  obtain ⟨l, hp, -, hm⟩ := hA
  have hA5 : InA (a - 5) M' := by
    refine ⟨l, hp, fun y hy => ?_, hm⟩
    have h1 := top_le l hp y hy
    rw [hm] at h1
    by_contra hc
    have : 2 ^ (a - 4) ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hX := prepend_digit hA5
  have hM2 := prepend_digit hX
  -- identity M = 3(3M' + 2^(a−5) − 1) + 2^(a−5) − 1
  have e3 : 3 ^ v = 9 * 3 ^ (v - 2) := by
    rw [show v = (v - 2) + 2 by omega, Nat.pow_add]; simp; ring
  have ea : 2 ^ (a + 1) = 64 * 2 ^ (a - 5) := by
    rw [show a + 1 = (a - 5) + 6 by omega, Nat.pow_add]; ring
  have eb : 2 ^ (a - 2) = 8 * 2 ^ (a - 5) := by
    rw [show a - 2 = (a - 5) + 3 by omega, Nat.pow_add]; ring
  have h1 : 1 ≤ 2 ^ (a - 5) := Nat.one_le_two_pow
  have key : M = 3 * (3 * M' + (2 ^ (a - 5) - 1)) + (2 ^ (a - 5) - 1) := by
    rw [e3, ea] at hM; rw [eb] at hM'
    generalize 3 ^ (v - 2) = P at hM hM'
    generalize 2 ^ (a - 5) = Q at hM hM' h1 ⊢
    omega
  exact ⟨a - 5, key ▸ hM2⟩

/-- Control: `a = 16`, `v = 11` from `a − 3 = 13`, `v − 2 = 9` (`M(13, 9) = 1650`, `M(16, 11) = 23038`). -/
example : 2 * 23038 + 2 ^ (16 + 1) = 3 ^ 11 + 1 ∧ 2 * 1650 + 2 ^ (16 - 2) = 3 ^ (11 - 2) + 1 ∧ 1650 + 1 < 2 ^ (16 - 4) := by
  decide

#print axioms sharp_recursion

end RelaxedCollatz.Hole35Light
