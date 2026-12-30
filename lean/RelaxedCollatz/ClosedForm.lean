import RelaxedCollatz.Basic

/-!
# The closed form

`n` is reachable iff `2 ^ a = 3 ^ k * n + c` where
`c = ∑_{i=1..k} 3^(k-i) 2^(h_i)` with `0 ≤ h_1 ≤ … ≤ h_k ≤ a`.

The staircase is stored as the list `[h_k, …, h_1]` (non-increasing).
-/

namespace RelaxedCollatz

/-- The staircase sum of a list `[h_k, …, h_1]`:
`cOf [h_k, …, h_1] = ∑ 3^(k-i) 2^(h_i)`. -/
def cOf : List ℕ → ℕ
  | [] => 0
  | h :: t => 3 * cOf t + 2 ^ h

/-- `HasFormula n`: there is a staircase formula for `n`. -/
def HasFormula (n : ℕ) : Prop :=
  ∃ (a : ℕ) (l : List ℕ), l.Pairwise (· ≥ ·) ∧ (∀ h ∈ l, h ≤ a) ∧
    2 ^ a = 3 ^ l.length * n + cOf l

theorem cOf_map_succ (l : List ℕ) : cOf (l.map (· + 1)) = 2 * cOf l := by
  induction l with
  | nil => rfl
  | cons h t ih => simp only [List.map_cons, cOf, ih, pow_succ]; ring

theorem cOf_append_zero (l : List ℕ) : cOf (l ++ [0]) = cOf l + 3 ^ l.length := by
  induction l with
  | nil => simp [cOf]
  | cons h t ih => simp only [List.cons_append, cOf, ih, List.length_cons, pow_succ]; ring

/-- Every reachable number has a staircase formula. -/
theorem Reach.hasFormula {n : ℕ} (h : Reach n) : HasFormula n := by
  induction h with
  | one => exact ⟨0, [], List.Pairwise.nil, by simp, by simp [cOf]⟩
  | @double x _ ih =>
    obtain ⟨a, l, hp, hb, he⟩ := ih
    refine ⟨a + 1, l.map (· + 1), ?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact hp.imp (fun h => by omega)
    · intro h hh
      obtain ⟨h', hh', rfl⟩ := List.mem_map.mp hh
      have := hb h' hh'
      omega
    · rw [cOf_map_succ, List.length_map, pow_succ, he]; ring
  | @third x _ _ ih =>
    obtain ⟨a, l, hp, hb, he⟩ := ih
    refine ⟨a, l ++ [0], ?_, ?_, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨hp, List.pairwise_singleton _ _, ?_⟩
      intro u _ v hv
      simp only [List.mem_singleton] at hv
      omega
    · intro h hh
      rcases List.mem_append.mp hh with h1 | h1
      · exact hb h h1
      · simp only [List.mem_singleton] at h1; omega
    · rw [cOf_append_zero, List.length_append, List.length_singleton, pow_succ, he]; ring

theorem Reach.two_pow_mul {y : ℕ} (hy : Reach y) (a : ℕ) : Reach (2 ^ a * y) := by
  induction a with
  | zero => simpa using hy
  | succ a ih => rw [pow_succ, mul_comm (2 ^ a) 2, mul_assoc]; exact Reach.double ih

/-- The general converse: a staircase identity ending at a reachable `y`. -/
theorem reach_of_stair (n : ℕ) (hn : 0 < n) : ∀ (l : List ℕ) (a y : ℕ), Reach y →
    l.Pairwise (· ≥ ·) → (∀ h ∈ l, h ≤ a) →
    2 ^ a * y = 3 ^ l.length * n + cOf l → Reach n := by
  intro l
  induction l with
  | nil =>
    intro a y hy _ _ he
    simp only [List.length_nil, pow_zero, one_mul, cOf, add_zero] at he
    rw [← he]
    exact hy.two_pow_mul a
  | cons h t ih =>
    intro a y hy hp hb he
    have hha : h ≤ a := hb h (List.mem_cons_self)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hha
    simp only [List.length_cons, cOf] at he
    -- `2^h ∣ 3 * (3^len n + cOf t)`, hence `2^h ∣ 3^len n + cOf t`
    have hdvd3 : 2 ^ h ∣ 3 * (3 ^ t.length * n + cOf t) := by
      have h1 : 2 ^ h ∣ 2 ^ (h + d) * y := Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) y
      have h2 : 2 ^ (h + d) * y = 3 * (3 ^ t.length * n + cOf t) + 2 ^ h := by
        rw [he, pow_succ]; ring
      rw [h2] at h1
      exact (Nat.dvd_add_left (dvd_refl _)).mp h1
    have hcop : Nat.Coprime (2 ^ h) 3 := Nat.Coprime.pow_left h (by norm_num)
    obtain ⟨x, hx⟩ := hcop.dvd_of_dvd_mul_left hdvd3
    have hxpos : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h0 | h0
      · subst h0
        have : 0 < 3 ^ t.length * n := by positivity
        omega
      · exact h0
    -- the value before the last tripling is `x`, and `3x + 1 = 2^d * y`
    have h3 : 2 ^ d * y = 3 * x + 1 := by
      have h2 : 2 ^ (h + d) * y = 3 * (2 ^ h * x) + 2 ^ h := by
        rw [he, pow_succ, ← hx]; ring
      have h4 : 2 ^ h * (2 ^ d * y) = 2 ^ h * (3 * x + 1) := by
        rw [← mul_assoc, ← pow_add, h2]; ring
      exact Nat.eq_of_mul_eq_mul_left (by positivity) h4
    have hr : Reach (3 * x + 1) := by
      rw [← h3]
      exact hy.two_pow_mul d
    refine ih h x (Reach.third hxpos hr) (List.Pairwise.of_cons hp) ?_ hx.symm
    intro u hu
    exact List.rel_of_pairwise_cons hp hu

/-- **Closed form.** A positive `n` is reachable iff it has a staircase formula. -/
theorem reach_iff_hasFormula {n : ℕ} (hn : 0 < n) : Reach n ↔ HasFormula n := by
  constructor
  · exact Reach.hasFormula
  · rintro ⟨a, l, hp, hb, he⟩
    exact reach_of_stair n hn l a 1 Reach.one hp hb (by rw [mul_one]; exact he)

/-- The conjecture in closed form. -/
theorem relaxedCoverage_iff : RelaxedCoverage ↔ ∀ n : ℕ, 0 < n → HasFormula n := by
  constructor
  · intro h n hn; exact (h n hn).hasFormula
  · intro h n hn; exact (reach_iff_hasFormula hn).mpr (h n hn)

end RelaxedCollatz
