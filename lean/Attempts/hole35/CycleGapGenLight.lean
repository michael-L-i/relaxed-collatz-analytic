import Attempts.hole35.CycleGapLight

/-!
# Track `hole35`, round 469 (ledger A993): the cycle gap theorem without bestness

Paper: notes §2069–§2072.  In A991/A992 bestness was used only to restrict the splits to `2^h > 3^b`.  The split
inequality `X ≥ (2^(h₁) − 1)·B_(k−b)` needs only `2^(j−h₁) < 3^(k−b)`, which `y < x` forces.

* `cycle_gap_gen` : for **any** `(j, k)` with `2^j ≤ 3^k`, a cycle element `x` with `x·D < 2B_k` and
  `x·D − B_k < (2^h − 1)·B_(k−b)` for every split `1 ≤ b < k`, `h ≤ j`, `2^(j−h) < 3^(k−b)` is the minimum of its cycle.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem cycle_gap_gen {x k j y a b h₁ h₂ : Nat} (hjk : 2 ^ j ≤ 3 ^ k) (hx0 : 0 < x)
    (hx2 : x * (3 ^ k - 2 ^ j) < 2 * Bq k)
    (hX : ∀ b' h, 1 ≤ b' → b' < k → h ≤ j → 2 ^ (j - h) < 3 ^ (k - b') →
      x * (3 ^ k - 2 ^ j) + Bq (k - b') < Bq k + 2 ^ h * Bq (k - b'))
    (r1 : RR x y b h₁) (r2 : RR y x a h₂) (hab : b + a = k) (hh : h₁ + h₂ = j) :
    x ≤ y := by
  by_contra hlt
  push Not at hlt
  obtain ⟨P, Q, hP, hQ, hP1, hP2, hQ1, hQ2⟩ := two_point r1 r2
  have hps : 0 < x := hx0
  -- a ≥ 1
  have ha : 1 ≤ a := by
    by_contra h0
    have : a = 0 := by omega
    subst this
    simp [Bq] at hQ2
    subst hQ2
    have : x ≤ x * 2 ^ h₂ := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    (simp at hQ) <;> omega
  have hk1 : 1 ≤ k := by omega
  have hBa : 1 ≤ Bq a := by
    have h2 := two_Bq a
    have : 3 ≤ 3 ^ a := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    omega
  -- y > 0
  have hy0 : 0 < y := by
    rcases Nat.eq_zero_or_pos y with h0 | h0
    · subst h0
      have := Nat.mul_pos hps (Nat.two_pow_pos h₂)
      (simp at hQ) <;> omega
    · exact h0
  -- floor
  have hfl := cycle_member_lower r1 r2 (by omega) (by omega) hk1 hjk hy0
  set D := 3 ^ k - 2 ^ j with hD
  -- b ≥ 1
  have hb : 1 ≤ b := by
    by_contra h0
    have : b = 0 := by omega
    subst this
    simp [Bq] at hP2
    subst hP2
    simp at hP
    have hh1 : 1 ≤ h₁ := by
      rcases Nat.eq_zero_or_pos h₁ with h0 | h0
      · subst h0; simp at hP; omega
      · exact h0
    have hy2 : y * 2 ≤ y * 2 ^ h₁ := Nat.mul_le_mul_left _ (by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ h₁ := Nat.pow_le_pow_right (by norm_num) hh1)
    have h2y : 2 * y ≤ x := by omega
    have := Nat.mul_le_mul_right D h2y
    rw [mul_assoc] at this
    omega
  have hbk : b < k := by omega
  -- 2^h₂ < 3^a
  have h23 : 2 ^ h₂ < 3 ^ a := by
    by_contra hc
    push Not at hc
    have h1 : 3 ^ a * y < 3 ^ a * x := Nat.mul_lt_mul_of_pos_left hlt (by positivity)
    have h2 : 3 ^ a * x ≤ 2 ^ h₂ * x := Nat.mul_le_mul_right _ hc
    rw [mul_comm (2 ^ h₂)] at h2
    omega
  -- the two-point identity  2^s·3^k = 2^s·2^j + 2^h₁·Q + 3^a·P
  have e1 : 3 ^ a * (y * 2 ^ h₁) + 3 ^ a * P = 3 ^ a * (3 ^ b * x) := by rw [← Nat.mul_add, hP]
  have e2 : 2 ^ h₁ * (x * 2 ^ h₂) + 2 ^ h₁ * Q = 2 ^ h₁ * (3 ^ a * y) := by rw [← Nat.mul_add, hQ]
  have e3 : 3 ^ a * (y * 2 ^ h₁) = 2 ^ h₁ * (3 ^ a * y) := by ring
  have e4 : 3 ^ a * (3 ^ b * x) = x * 3 ^ k := by rw [← hab, pow_add]; ring
  have e5 : 2 ^ h₁ * (x * 2 ^ h₂) = x * 2 ^ j := by rw [← hh, pow_add]; ring
  have key : x * 3 ^ k = x * 2 ^ j + 2 ^ h₁ * Q + 3 ^ a * P := by omega
  have hDs : x * D = 2 ^ h₁ * Q + 3 ^ a * P := by
    rw [hD, Nat.mul_sub]; omega
  have hBk : Bq k = Bq a + 3 ^ a * Bq b := by rw [← hab, add_comm, Bq_add]
  have hka : k - b = a := by omega
  have hXb := hX b h₁ hb hbk (by omega) (by rw [show j - h₁ = h₂ by omega, hka]; exact h23)
  rw [hka] at hXb
  have m1 : 2 ^ h₁ * Bq a ≤ 2 ^ h₁ * Q := Nat.mul_le_mul_left _ hQ1
  have m2 : 3 ^ a * Bq b ≤ 3 ^ a * P := Nat.mul_le_mul_left _ hP1
  omega

#print axioms cycle_gap_gen

end RelaxedCollatz.Hole35Light
