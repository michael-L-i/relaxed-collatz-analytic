import Attempts.hole35.ReverseWords

/-! C-R72 §3. Arithmetic separation of long black runs. -/
namespace RelaxedCollatz.Hole35Light.Sparse.Coin

private theorem small_dvd_zero {D z : ℤ} (hd : D ∣ z) (h : |z| < D) : z = 0 := by
  by_contra hne
  have habs : D ∣ |z| := by
    rcases le_total 0 z with hz | hz
    · rwa [abs_of_nonneg hz]
    · rw [abs_of_nonpos hz]
      exact dvd_neg.mpr hd
  have hl := Int.le_of_dvd (abs_pos.mpr hne) habs
  omega

theorem black_successor {a b : ℤ} {m w : ℕ} (hw : w ≤ 2)
    (ha : 1000 * |a| ≤ 3 ^ (m + w)) (hb : 1000 * |b| ≤ 3 ^ m)
    (h : (3 : ℤ) ^ m ∣ 4 * b - a) : 4 * b = a := by
  rw [pow_add] at ha
  have bound : (3 : ℤ) ^ w ≤ 9 := by
    exact pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) hw
  have e := mul_le_mul_of_nonneg_left bound (by positivity : (0 : ℤ) ≤ 3 ^ m)
  have hp : (0 : ℤ) < 3 ^ m := by positivity
  apply sub_eq_zero.mp
  apply small_dvd_zero h
  rw [abs_lt]
  have ha' := neg_le_abs a
  have hb' := neg_le_abs b
  have hc := le_abs_self a
  have hd := le_abs_self b
  omega

private theorem power_gap (R : ℕ) (hR : 4 ≤ R) :
    (2 : ℤ) * (3 ^ R + 1) < 4 ^ R := by
  induction R, hR using Nat.le_induction with
  | base => norm_num
  | succ i _ ih =>
    rw [pow_succ, pow_succ]
    have hp : (0 : ℤ) < 3 ^ i := by positivity
    omega

theorem cluster_gap {R p h : ℕ} {k₁ k₂ : ℤ} (hR : 1 ≤ R) (hh : h ≤ R)
    (hne : k₁ ≠ 0) (hk₁ : |k₁| ≤ 2 * 4 ^ p) (hk₂ : |k₂| ≤ 2 * 4 ^ p)
    (congr : (4 : ℤ) ^ (R + p) ∣ 3 ^ h * k₁ - k₂) : h ≤ 4 * (p + 1) := by
  by_cases hR4 : 4 ≤ R
  swap; · omega
  have hp : (0 : ℤ) < 4 ^ p := by positivity
  have h2 : (0 : ℤ) < 3 ^ h := by positivity
  have bound : |(3 : ℤ) ^ h * k₁ - k₂| < 4 ^ (R + p) := by
    calc
      _ ≤ |(3 : ℤ) ^ h * k₁| + |k₂| := abs_sub _ _
      _ = 3 ^ h * |k₁| + |k₂| := by rw [abs_mul, abs_of_pos h2]
      _ ≤ 3 ^ R * (2 * 4 ^ p) + 2 * 4 ^ p := by
        exact add_le_add (mul_le_mul (pow_le_pow_right₀ (by norm_num) hh)
          hk₁ (abs_nonneg _) (by positivity)) hk₂
      _ = 2 * (3 ^ R + 1) * 4 ^ p := by ring
      _ < _ := by rw [pow_add]; exact mul_lt_mul_of_pos_right (power_gap R hR4) hp
  have eq := sub_eq_zero.mp (small_dvd_zero congr bound)
  have hpos := abs_pos.mpr hne
  have low : (3 : ℤ) ^ h ≤ |k₂| := by
    rw [← eq, abs_mul, abs_of_pos h2]
    exact le_mul_of_one_le_right h2.le (by omega)
  have high : (2 : ℤ) * 4 ^ p ≤ 3 ^ (4 * (p + 1)) := by
    rw [pow_mul, pow_succ]
    have e : (4 : ℤ) ^ p ≤ (3 ^ 4) ^ p := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    norm_num at e ⊢
    omega
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℤ) < 3)).mp
    (low.trans (hk₂.trans high))

/-- The first modulus has h more trits than the second. -/
theorem long_return_separation {R p h t : ℕ} {k₁ k₂ a₁ a₂ u : ℤ}
    (hR : 1 ≤ R) (hh : h ≤ R) (hp : 1 ≤ p) (hu : ¬ (4 : ℤ) ∣ u)
    (first : 4 ^ p * a₁ = u + k₁ * 3 ^ (t + h))
    (second : 4 ^ p * a₂ = u + k₂ * 3 ^ t)
    (hl₁ : 4 ^ R ∣ a₁) (hl₂ : 4 ^ R ∣ a₂)
    (hk₁ : |k₁| ≤ 2 * 4 ^ p) (hk₂ : |k₂| ≤ 2 * 4 ^ p) : h ≤ 4 * (p + 1) := by
  have hne : k₁ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, add_zero] at first
    apply hu
    rw [← first]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : p ≠ 0)) _
  apply cluster_gap hR hh hne hk₁ hk₂
  have cop : IsCoprime ((4 : ℤ) ^ (R + p)) (3 ^ t) :=
    IsCoprime.pow (⟨1, -1, by norm_num⟩ : IsCoprime (4 : ℤ) 3)
  apply cop.dvd_of_dvd_mul_left
  have eq : (3 : ℤ) ^ t * (3 ^ h * k₁ - k₂) = 4 ^ p * (a₁ - a₂) := by
    rw [mul_sub (4 ^ p), first, second, pow_add]
    ring
  rw [eq, add_comm R p, pow_add]
  exact mul_dvd_mul (dvd_refl _) (dvd_sub hl₁ hl₂)

#print axioms long_return_separation
#print axioms black_successor
#print axioms cluster_gap
end RelaxedCollatz.Hole35Light.Sparse.Coin
