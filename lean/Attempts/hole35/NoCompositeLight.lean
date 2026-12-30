import Attempts.hole35.NoSubloopLight

/-!
# Track `hole35`, round 483 (ledger A1007): no composites at best approximants, kernel-checked

Paper: notes §2101–§2104.  A995 stated "no cycle at a best approximant is a composite, at any scale" on paper (via the
A969 thresholds).  Direct Lean proof:

* `stair_lower_type` : a staircase `cOf e = q·(3^k − 2^j)` with `|e| = k ≥ 1` forces `2^j < 3^k`.
* `no_composite_best` : at a best lower approximant `(j, k)` there are no staircases at `(j₁, k₁)` and `(j₂, k₂)` with
  `k₁, k₂ ≥ 1`, `k₁ + k₂ = k`, `j₁ + j₂ = j` (any scales).  So `compose_gen` / `stair_compose` never produce a staircase at a
  best approximant.
With `no_subloop` (A1006): **best-approximant cycles are irreducible — neither composites nor carrying sub-loops — fully
kernel-checked.**
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem stair_lower_type {e : List Nat} {q j k : Nat} (hl : e.length = k) (hk : 1 ≤ k)
    (hc : cOf e = q * (3 ^ k - 2 ^ j)) : 2 ^ j < 3 ^ k := by
  have h1 := stair_scale_lower hc
  rw [hl] at h1
  have hB : 1 ≤ Bq k := by
    have h2 := two_Bq k
    have : 3 ≤ 3 ^ k := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  by_contra hc'
  push Not at hc'
  have : 3 ^ k - 2 ^ j = 0 := by omega
  rw [this, mul_zero] at h1
  omega

theorem no_composite_best {j k j₁ k₁ j₂ k₂ q₁ q₂ : Nat} {e₁ e₂ : List Nat}
    (hbest : ∀ b' h, 1 ≤ b' → b' < k → 2 ^ h < 3 ^ b' → 3 ^ k * 2 ^ h ≤ 3 ^ b' * 2 ^ j)
    (hl₁ : e₁.length = k₁) (hl₂ : e₂.length = k₂) (hk1 : 1 ≤ k₁) (hk2 : 1 ≤ k₂)
    (hc₁ : cOf e₁ = q₁ * (3 ^ k₁ - 2 ^ j₁)) (hc₂ : cOf e₂ = q₂ * (3 ^ k₂ - 2 ^ j₂))
    (hk : k₁ + k₂ = k) (hj : j₁ + j₂ = j) : False :=
  ballot_unique hbest hk hj hk1 (by omega) (stair_lower_type hl₁ hk1 hc₁) (stair_lower_type hl₂ hk2 hc₂)

#print axioms stair_lower_type
#print axioms no_composite_best

end RelaxedCollatz.Hole35Light
