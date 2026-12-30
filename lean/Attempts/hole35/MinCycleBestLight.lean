import Attempts.hole35.TwoPointLight

/-!
# Track `hole35`, round 467 (ledger A991): MinCycle at best approximants, uniformly, below a top band for `X`

Paper: notes §2061–§2064.  Let `(j, k)` be a best lower approximant (`hbest`: no `b' < k` has `1 < 3^b'/2^h < 3^k/2^j`),
`s` the minimal scale (`2^(s−1)·D < B_k`), and `X := 2^s·D − B_k` (the MinScale number, A976).

* `mincycle_best` : if for every split `1 ≤ b < k`, `3^b < 2^h ≤ 2^j` we have `X < (2^h − 1)·B_(k−b)` (`hX`), then **every
  element `y` of every relaxed cycle through `2^s` satisfies `y ≥ 2^s`** — `2^s` is the cycle minimum (MinCycle).
  Proof: `two_point` gives `2^s·D = 3^a P + 2^(h₁) Q` with `P ≥ B_b`, `Q ≥ B_a`, so `X ≥ (2^(h₁) − 1)·B_a`; `y < 2^s` forces
  `2^(h₂) < 3^a`, hence (bestness) `2^(h₁) > 3^b`; edge splits die by `cycle_member_lower` and minimality.
* `mincycle_best_simple` : the hypothesis holds whenever **`X < 3^(k−1)`** (since `(2^h − 1)·B_a ≥ 3^b·B_a ≥ 3^(k−1)`).
Only the two-point *lower* bounds are used.  Failure of MinCycle at a best approximant needs `X` in the top band
`[min_split (2^h − 1)·B_(k−b), B_k)`, of relative size `≈ r − 1` (computed thresholds: ≈ `2^(j−1)`, from the Catalan splits
`3 − 2 = 1`, `9 − 8 = 1`).
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem mincycle_best {s k j y a b h₁ h₂ : Nat} (hjk : 2 ^ j ≤ 3 ^ k) (hs : 1 ≤ s)
    (hmin : 2 ^ (s - 1) * (3 ^ k - 2 ^ j) < Bq k)
    (hbest : ∀ b' h, 1 ≤ b' → b' < k → 2 ^ h < 3 ^ b' → 3 ^ k * 2 ^ h ≤ 3 ^ b' * 2 ^ j)
    (hX : ∀ b' h, 1 ≤ b' → b' < k → 3 ^ b' < 2 ^ h → h ≤ j →
      2 ^ s * (3 ^ k - 2 ^ j) + Bq (k - b') < Bq k + 2 ^ h * Bq (k - b'))
    (r1 : RR (2 ^ s) y b h₁) (r2 : RR y (2 ^ s) a h₂) (hab : b + a = k) (hh : h₁ + h₂ = j) :
    2 ^ s ≤ y := by
  by_contra hlt
  push Not at hlt
  obtain ⟨P, Q, hP, hQ, hP1, hP2, hQ1, hQ2⟩ := two_point r1 r2
  have hps : 0 < 2 ^ s := Nat.two_pow_pos s
  -- a ≥ 1
  have ha : 1 ≤ a := by
    by_contra h0
    have : a = 0 := by omega
    subst this
    simp [Bq] at hQ2
    subst hQ2
    have : 2 ^ s ≤ 2 ^ s * 2 ^ h₂ := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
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
    have e2 : 2 ^ s = 2 * 2 ^ (s - 1) := by rw [← Nat.pow_succ']; congr 1; omega
    have hy2 : y * 2 ≤ y * 2 ^ h₁ := Nat.mul_le_mul_left _ (by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ h₁ := Nat.pow_le_pow_right (by norm_num) hh1)
    have hyle : y ≤ 2 ^ (s - 1) := by omega
    have := Nat.mul_le_mul_right D hyle
    omega
  have hbk : b < k := by omega
  -- 2^h₂ < 3^a
  have h23 : 2 ^ h₂ < 3 ^ a := by
    by_contra hc
    push Not at hc
    have h1 : 3 ^ a * y < 3 ^ a * 2 ^ s := Nat.mul_lt_mul_of_pos_left hlt (by positivity)
    have h2 : 3 ^ a * 2 ^ s ≤ 2 ^ h₂ * 2 ^ s := Nat.mul_le_mul_right _ hc
    rw [mul_comm (2 ^ h₂)] at h2
    omega
  -- 3^b < 2^h₁ (bestness)
  have h32 : 3 ^ b < 2 ^ h₁ := by
    by_contra hc
    push Not at hc
    have hne : 2 ^ h₁ ≠ 3 ^ b := by
      intro he
      have h3 : 3 ^ b % 2 = 1 := by rw [Nat.pow_mod]; norm_num
      rcases Nat.eq_zero_or_pos h₁ with h0 | h0
      · subst h0
        have : 3 ^ b = 1 := by rw [← he]; simp
        have : 3 ≤ 3 ^ b := by
          calc 3 = 3 ^ 1 := by norm_num
            _ ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) hb
        omega
      · have : 2 ^ h₁ % 2 = 0 := by
          rw [show h₁ = (h₁ - 1) + 1 by omega, Nat.pow_succ]; simp
        omega
    have hlt2 : 2 ^ h₁ < 3 ^ b := lt_of_le_of_ne hc hne
    have hB := hbest b h₁ hb hbk hlt2
    have e1 : 2 ^ j = 2 ^ h₁ * 2 ^ h₂ := by rw [← hh, pow_add]
    have e2 : 3 ^ k = 3 ^ b * 3 ^ a := by rw [← hab, pow_add]
    rw [e1, e2] at hB
    have : 3 ^ b * (2 ^ h₁ * 2 ^ h₂) < 3 ^ b * (2 ^ h₁ * 3 ^ a) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left h23 (Nat.two_pow_pos _)) (by positivity)
    nlinarith
  -- the two-point identity  2^s·3^k = 2^s·2^j + 2^h₁·Q + 3^a·P
  have e1 : 3 ^ a * (y * 2 ^ h₁) + 3 ^ a * P = 3 ^ a * (3 ^ b * 2 ^ s) := by rw [← Nat.mul_add, hP]
  have e2 : 2 ^ h₁ * (2 ^ s * 2 ^ h₂) + 2 ^ h₁ * Q = 2 ^ h₁ * (3 ^ a * y) := by rw [← Nat.mul_add, hQ]
  have e3 : 3 ^ a * (y * 2 ^ h₁) = 2 ^ h₁ * (3 ^ a * y) := by ring
  have e4 : 3 ^ a * (3 ^ b * 2 ^ s) = 2 ^ s * 3 ^ k := by rw [← hab, pow_add]; ring
  have e5 : 2 ^ h₁ * (2 ^ s * 2 ^ h₂) = 2 ^ s * 2 ^ j := by rw [← hh, pow_add]; ring
  have key : 2 ^ s * 3 ^ k = 2 ^ s * 2 ^ j + 2 ^ h₁ * Q + 3 ^ a * P := by omega
  have hDs : 2 ^ s * D = 2 ^ h₁ * Q + 3 ^ a * P := by
    rw [hD, Nat.mul_sub]; omega
  have hBk : Bq k = Bq a + 3 ^ a * Bq b := by rw [← hab, add_comm, Bq_add]
  have hka : k - b = a := by omega
  have hXb := hX b h₁ hb hbk h32 (by omega)
  rw [hka] at hXb
  have m1 : 2 ^ h₁ * Bq a ≤ 2 ^ h₁ * Q := Nat.mul_le_mul_left _ hQ1
  have m2 : 3 ^ a * Bq b ≤ 3 ^ a * P := Nat.mul_le_mul_left _ hP1
  omega

/-- The simple sufficient condition `X < 3^(k−1)`. -/
theorem mincycle_best_simple {s k j : Nat} (hX3 : 2 ^ s * (3 ^ k - 2 ^ j) < Bq k + 3 ^ (k - 1)) :
    ∀ b' h, 1 ≤ b' → b' < k → 3 ^ b' < 2 ^ h → h ≤ j →
      2 ^ s * (3 ^ k - 2 ^ j) + Bq (k - b') < Bq k + 2 ^ h * Bq (k - b') := by
  intro b' h hb1 hbk h3 _
  -- (2^h − 1)·B_a ≥ 3^b'·B_a = (3^k − 3^b')/2 ≥ 3^(k−1)
  have hB2 := two_Bq (k - b')
  have e : 3 ^ k = 3 ^ b' * 3 ^ (k - b') := by rw [← pow_add]; congr 1; omega
  have e1 : 3 ^ (k - 1) * 3 = 3 ^ k := by rw [← Nat.pow_succ]; congr 1; omega
  have hb3 : 3 ^ b' * 3 ≤ 3 ^ k := by
    rw [e]
    have : 3 ≤ 3 ^ (k - b') := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (k - b') := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact Nat.mul_le_mul_left _ this
  have h1 : (3 ^ b' + 1) * Bq (k - b') ≤ 2 ^ h * Bq (k - b') := Nat.mul_le_mul_right _ (by omega)
  -- 2·3^b'·B_a = 3^k − 3^b'
  have h2 : 2 * (3 ^ b' * Bq (k - b')) + 3 ^ b' = 3 ^ k := by rw [e, ← hB2]; ring
  have h1' : 3 ^ b' * Bq (k - b') + Bq (k - b') ≤ 2 ^ h * Bq (k - b') := by
    rw [add_mul, one_mul] at h1; exact h1
  omega

#print axioms mincycle_best
#print axioms mincycle_best_simple

end RelaxedCollatz.Hole35Light
