import Attempts.hole35.NoThreeLight

/-!
# Track `hole35`, round 466 (ledger A990): the two-point equations of a relaxed cycle — MinCycle by arithmetic

Paper: notes §2057–§2060.
* `path_formula` : a relaxed path `x ⇝ y` with `t` triplings and `h` halvings satisfies `y·2^h + C = 3^t·x` with
  `B_t ≤ C ≤ 2^h·B_t`.
* `two_point` : if `x` and `y` lie on one relaxed cycle at `(j, k)` (paths `x ⇝ y` with `(b, h₁)` and `y ⇝ x` with
  `(k − b, j − h₁)`), then `P := 3^b x − 2^(h₁) y ∈ [B_b, 2^(h₁) B_b]` and `Q := 3^(k−b) y − 2^(j−h₁) x ∈ [B_(k−b), 2^(j−h₁) B_(k−b)]`.
  (Determinant of the 2×2 system is `3^k − 2^j = D`.)
With `cycle_member_lower` (`B_k ≤ y·D`) and `cycle_not_three`, this turns "`2^(s_min)` is the minimum of every cycle through
it" (MinCycle) into a finite integer-feasibility question per `(j, k)`: for each split `(b, h₁)` the admissible `y` form an
interval.  Computed: empty at every near-tie `k ≤ 60` (bare conditions suffice except `(44,28)`, `(63,40)`, which need
`3 ∤ y`) — so **MinCycle holds at every near-tie with k ≤ 60** (Lean lemma + exact per-`(j,k)` arithmetic).
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem path_formula {x y t h : Nat} (hr : RR x y t h) :
    ∃ C, y * 2 ^ h + C = 3 ^ t * x ∧ Bq t ≤ C ∧ C ≤ 2 ^ h * Bq t := by
  induction hr with
  | refl x => exact ⟨0, by simp, by simp [Bq], by simp [Bq]⟩
  | @trip x y t h hx _ ih =>
    obtain ⟨C, hC, hlo, hhi⟩ := ih
    refine ⟨C + 3 ^ t, ?_, ?_, ?_⟩
    · have e : 3 ^ t * (3 * x - 1) + 3 ^ t = 3 ^ (t + 1) * x := by
        rw [Nat.pow_succ, Nat.mul_sub, mul_one]
        have : 3 ^ t ≤ 3 ^ t * (3 * x) := Nat.le_mul_of_pos_right _ (by omega)
        rw [show 3 ^ t * 3 * x = 3 ^ t * (3 * x) by ring]; omega
      omega
    · rw [Bq_succ]; omega
    · rw [Bq_succ, Nat.mul_add]
      have : 3 ^ t ≤ 2 ^ h * 3 ^ t := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos h)
      omega
  | @half x y t h hx _ ih =>
    obtain ⟨C, hC, hlo, hhi⟩ := ih
    refine ⟨2 * C, ?_, by omega, ?_⟩
    · have e : x = 2 * (x / 2) := by omega
      rw [Nat.pow_succ]
      calc y * (2 ^ h * 2) + 2 * C = 2 * (y * 2 ^ h + C) := by ring
        _ = 2 * (3 ^ t * (x / 2)) := by rw [hC]
        _ = 3 ^ t * (2 * (x / 2)) := by ring
        _ = 3 ^ t * x := by rw [← e]
    · rw [Nat.pow_succ]; nlinarith

/-- **Two-point equations** of a relaxed cycle. -/
theorem two_point {x y b a h₁ h₂ : Nat} (r1 : RR x y b h₁) (r2 : RR y x a h₂) :
    ∃ P Q, y * 2 ^ h₁ + P = 3 ^ b * x ∧ x * 2 ^ h₂ + Q = 3 ^ a * y ∧
      Bq b ≤ P ∧ P ≤ 2 ^ h₁ * Bq b ∧ Bq a ≤ Q ∧ Q ≤ 2 ^ h₂ * Bq a := by
  obtain ⟨P, hP, hP1, hP2⟩ := path_formula r1
  obtain ⟨Q, hQ, hQ1, hQ2⟩ := path_formula r2
  exact ⟨P, Q, hP, hQ, hP1, hP2, hQ1, hQ2⟩

#print axioms path_formula
#print axioms two_point

end RelaxedCollatz.Hole35Light
