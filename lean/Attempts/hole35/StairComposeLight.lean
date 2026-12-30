import Attempts.hole35.StaircaseStepLight

/-!
# Track `hole35`, round 407 (ledger A931): staircases compose — ST reduces to generator staircases

Paper: notes §1885–§1888.  The staircase supply conjecture ST (A930) asks for a staircase
(`cOf e = 2^s (3^k − 2^j)`, `e` nonincreasing of length `k`) for every step `(j, k)` the descent needs.

* `stair_compose` : if `e₁` is a staircase for `(j₁, k₁, s₁)`, `e₂` for `(j₂, k₂, s₂)`, `s₁ ≤ j₂ + s₂`, and the junction
  `x + (j₂ + s₂ − s₁) ≥ y` holds for `x ∈ e₁`, `y ∈ e₂`, then `e₁.map (· + (j₂ + s₂ − s₁)) ++ e₂` is a staircase for
  `(j₁ + j₂, k₁ + k₂, s₂)`.
`(38, 24) = 2·(19, 12)`, `(57, 36) = 3·(19, 12)`, `(76, 48) = 4·(19, 12)`, `(103, 65) = (84, 53) + (19, 12)`, and
propagation is the step `(1, 1)` with `e = [0]`.  Computed (A931): the five generators `(1,1), (3,2), (11,7), (19,12),
(84,53)` and their compositions give the same irreducible set `{5, 10, 18, 83}` for tight `a ≤ 300` as the eight direct
staircases of A930.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem stair_compose {j₁ k₁ s₁ j₂ k₂ s₂ : Nat} {e₁ e₂ : List Nat}
    (hp₁ : e₁.Pairwise (· ≥ ·)) (hl₁ : e₁.length = k₁) (hc₁ : cOf e₁ = 2 ^ s₁ * (3 ^ k₁ - 2 ^ j₁))
    (hp₂ : e₂.Pairwise (· ≥ ·)) (hl₂ : e₂.length = k₂) (hc₂ : cOf e₂ = 2 ^ s₂ * (3 ^ k₂ - 2 ^ j₂))
    (hj₁ : 2 ^ j₁ ≤ 3 ^ k₁) (hj₂ : 2 ^ j₂ ≤ 3 ^ k₂) (hs : s₁ ≤ j₂ + s₂)
    (hjun : ∀ x ∈ e₁, ∀ y ∈ e₂, y ≤ x + (j₂ + s₂ - s₁)) :
    (e₁.map (· + (j₂ + s₂ - s₁)) ++ e₂).Pairwise (· ≥ ·) ∧
    (e₁.map (· + (j₂ + s₂ - s₁)) ++ e₂).length = k₁ + k₂ ∧
    cOf (e₁.map (· + (j₂ + s₂ - s₁)) ++ e₂) = 2 ^ s₂ * (3 ^ (k₁ + k₂) - 2 ^ (j₁ + j₂)) := by
  refine ⟨?_, by simp [hl₁, hl₂], ?_⟩
  · rw [List.pairwise_append]
    refine ⟨hp₁.map _ (fun x y hxy => by omega), hp₂, ?_⟩
    intro x hx y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    exact hjun z hz y hy
  · rw [cOf_append, cOf_map_add, List.length_map, hl₁, hc₁, hc₂]
    have hd : 2 ^ (j₂ + s₂ - s₁) * 2 ^ s₁ = 2 ^ j₂ * 2 ^ s₂ := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have hK : 3 ^ (k₁ + k₂) = 3 ^ k₁ * 3 ^ k₂ := Nat.pow_add 3 k₁ k₂
    have hJ : 2 ^ (j₁ + j₂) = 2 ^ j₁ * 2 ^ j₂ := Nat.pow_add 2 j₁ j₂
    have hle : 2 ^ j₁ * 2 ^ j₂ ≤ 3 ^ k₁ * 3 ^ k₂ := Nat.mul_le_mul hj₁ hj₂
    rw [hK, hJ, ← mul_assoc, hd]
    generalize 2 ^ j₁ = P at hj₁ hle ⊢
    generalize 2 ^ j₂ = Q at hj₂ hle ⊢
    generalize 2 ^ s₂ = S
    generalize 3 ^ k₁ = A at hj₁ hle ⊢
    generalize 3 ^ k₂ = C at hj₂ hle ⊢
    zify [hj₁, hj₂, hle]
    ring

/-- Control: `(38, 24)` as `(19, 12) ∘ (19, 12)` (junction: `0 + 19 ≥ 14`). -/
example : cOf ([14, 12, 12, 9, 8, 3, 3, 2, 2, 2, 0, 0].map (· + (19 + 6 - 6)) ++ [14, 12, 12, 9, 8, 3, 3, 2, 2, 2, 0, 0])
    = 2 ^ 6 * (3 ^ (12 + 12) - 2 ^ (19 + 19)) :=
  (stair_compose (by decide) rfl stair_19_12 (by decide) rfl stair_19_12 (by decide) (by decide) (by omega)
    (by decide)).2.2

#print axioms stair_compose

end RelaxedCollatz.Hole35Light
