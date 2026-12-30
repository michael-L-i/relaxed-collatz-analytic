import Attempts.hole35.Composite7648Light

/-!
# Track `hole35`, round 487 (ledger A1011): the junction lemma — composite candidates are composites when `X_tail` is not top-band

Paper: notes §2113–§2116.  A1010 left composites "conditional on the junction" `max(e_tail) ≤ j_tail + s_tail − s_head`.

* `digit_bound` : for a nonincreasing `e` of length `k + 1`, every digit `x` has `2^x + 3·B_k ≤ cOf e`; at a staircase
  `cOf e = 2^s·D` this is `2^x ≤ X + 1` with `X = 2^s D − B_(k+1)`.
* `compose_junction` : head staircase `e₁` (scale `2^(s₁)`), tail staircase `e₂` (scale `2^(s₂)`, length `k₂ + 1`),
  `s₁ ≤ j₂ + s₂`, and `cOf e₂ < 3·B_(k₂) + 2^(j₂ + s₂ − s₁ + 1)` (i.e. `X_tail + 1 < 2^(j₂ + s₂ − s₁ + 1)`) ⟹ the composite staircase at
  `(j₁ + j₂, k₁ + k₂ + 1)` with scale `2^(s₂)`.
Consequence: gap `s₁ − s₂ ≤ 1` — junction automatic at near-ties (`X < B < 2^j`); gap 2 — needs `X_tail < 2^(j₂−1) − 1`
(fails only in the top band).
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem digit_bound {h : Nat} {t : List Nat} (hp : (h :: t).Pairwise (· ≥ ·)) :
    ∀ x ∈ h :: t, 2 ^ x + 3 * Bq t.length ≤ cOf (h :: t) := by
  intro x hx
  have hc : cOf (h :: t) = 3 * cOf t + 2 ^ h := rfl
  have hB := stair_scale_lower (e := t) rfl
  have hxh : x ≤ h := by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_rfl
    · exact (List.pairwise_cons.mp hp).1 x hx'
  have : 2 ^ x ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hxh
  omega

theorem compose_junction {j₁ k₁ s₁ j₂ s₂ h : Nat} {e₁ t : List Nat}
    (hp₁ : e₁.Pairwise (· ≥ ·)) (hl₁ : e₁.length = k₁) (hc₁ : cOf e₁ = 2 ^ s₁ * (3 ^ k₁ - 2 ^ j₁))
    (hp₂ : (h :: t).Pairwise (· ≥ ·)) (hc₂ : cOf (h :: t) = 2 ^ s₂ * (3 ^ (t.length + 1) - 2 ^ j₂))
    (hj₁ : 2 ^ j₁ ≤ 3 ^ k₁) (hj₂ : 2 ^ j₂ ≤ 3 ^ (t.length + 1)) (hs : s₁ ≤ j₂ + s₂)
    (hX : cOf (h :: t) < 3 * Bq t.length + 2 ^ (j₂ + s₂ - s₁ + 1)) :
    cOf (e₁.map (· + (j₂ + s₂ - s₁)) ++ (h :: t)) = 2 ^ s₂ * (3 ^ (k₁ + (t.length + 1)) - 2 ^ (j₁ + j₂)) := by
  have hjun : ∀ x ∈ e₁, ∀ y ∈ h :: t, y ≤ x + (j₂ + s₂ - s₁) := by
    intro x _ y hy
    have hb := digit_bound hp₂ y hy
    by_contra hc
    have : 2 ^ (j₂ + s₂ - s₁ + 1) ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  exact (stair_compose hp₁ hl₁ hc₁ hp₂ rfl hc₂ hj₁ hj₂ hs hjun).2.2

#print axioms digit_bound
#print axioms compose_junction

end RelaxedCollatz.Hole35Light
