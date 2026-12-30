import Attempts.hole35.ReverseWords

/-! C-R72 §3. Arithmetic separation of long black runs. -/
namespace RelaxedCollatz.Hole35Light.ReverseFourier

private theorem small_dvd_zero {D z : ℤ} (hd : D ∣ z) (h : |z| < D) : z = 0 := by
  by_contra hne
  have habs : D ∣ |z| := by
    rcases le_total 0 z with hz | hz
    · rwa [abs_of_nonneg hz]
    · rw [abs_of_nonpos hz]
      exact dvd_neg.mpr hd
  have hl := Int.le_of_dvd (abs_pos.mpr hne) habs
  omega

theorem black_successor {a b : ℤ} {m w : ℕ} (hw : w ≤ 4)
    (ha : 1000 * |a| ≤ 2 ^ (m + w)) (hb : 1000 * |b| ≤ 2 ^ m)
    (h : (2 : ℤ) ^ m ∣ 9 * b - a) : 9 * b = a := by
  rw [pow_add] at ha
  have bound : (2 : ℤ) ^ w ≤ 16 := by
    exact pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hw
  have e := mul_le_mul_of_nonneg_left bound (by positivity : (0 : ℤ) ≤ 2 ^ m)
  have hp : (0 : ℤ) < 2 ^ m := by positivity
  apply sub_eq_zero.mp
  apply small_dvd_zero h
  rw [abs_lt]
  have ha' := neg_le_abs a
  have hb' := neg_le_abs b
  have hc := le_abs_self a
  have hd := le_abs_self b
  omega

private theorem power_gap (R : ℕ) (hR : 1 ≤ R) :
    (2 : ℤ) * (2 ^ R + 1) < 9 ^ R := by
  induction R, hR using Nat.le_induction with
  | base => norm_num
  | succ i _ ih =>
    rw [pow_succ, pow_succ]
    have hp : (0 : ℤ) < 2 ^ i := by positivity
    omega

theorem cluster_gap {R p h : ℕ} {k₁ k₂ : ℤ} (hR : 1 ≤ R) (hh : h ≤ R)
    (hne : k₁ ≠ 0) (hk₁ : |k₁| ≤ 2 * 9 ^ p) (hk₂ : |k₂| ≤ 2 * 9 ^ p)
    (congr : (9 : ℤ) ^ (R + p) ∣ 2 ^ h * k₁ - k₂) : h ≤ 4 * (p + 1) := by
  have hp : (0 : ℤ) < 9 ^ p := by positivity
  have h2 : (0 : ℤ) < 2 ^ h := by positivity
  have bound : |(2 : ℤ) ^ h * k₁ - k₂| < 9 ^ (R + p) := by
    calc
      _ ≤ |(2 : ℤ) ^ h * k₁| + |k₂| := abs_sub _ _
      _ = 2 ^ h * |k₁| + |k₂| := by rw [abs_mul, abs_of_pos h2]
      _ ≤ 2 ^ R * (2 * 9 ^ p) + 2 * 9 ^ p := by
        exact add_le_add (mul_le_mul (pow_le_pow_right₀ (by norm_num) hh)
          hk₁ (abs_nonneg _) (by positivity)) hk₂
      _ = 2 * (2 ^ R + 1) * 9 ^ p := by ring
      _ < _ := by rw [pow_add]; exact mul_lt_mul_of_pos_right (power_gap R hR) hp
  have eq := sub_eq_zero.mp (small_dvd_zero congr bound)
  have hpos := abs_pos.mpr hne
  have low : (2 : ℤ) ^ h ≤ |k₂| := by
    rw [← eq, abs_mul, abs_of_pos h2]
    exact le_mul_of_one_le_right h2.le (by omega)
  have high : (2 : ℤ) * 9 ^ p ≤ 2 ^ (4 * (p + 1)) := by
    rw [pow_mul, pow_succ]
    have e : (9 : ℤ) ^ p ≤ (2 ^ 4) ^ p := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    norm_num at e ⊢
    omega
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℤ) < 2)).mp
    (low.trans (hk₂.trans high))

/-- The first modulus has h more bits than the second. -/
theorem long_return_separation {R p h t : ℕ} {k₁ k₂ a₁ a₂ u : ℤ}
    (hR : 1 ≤ R) (hh : h ≤ R) (hp : 1 ≤ p) (hu : ¬ (9 : ℤ) ∣ u)
    (first : 9 ^ p * a₁ = u + k₁ * 2 ^ (t + h))
    (second : 9 ^ p * a₂ = u + k₂ * 2 ^ t)
    (hl₁ : 9 ^ R ∣ a₁) (hl₂ : 9 ^ R ∣ a₂)
    (hk₁ : |k₁| ≤ 2 * 9 ^ p) (hk₂ : |k₂| ≤ 2 * 9 ^ p) : h ≤ 4 * (p + 1) := by
  have hne : k₁ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, add_zero] at first
    apply hu
    rw [← first]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : p ≠ 0)) _
  apply cluster_gap hR hh hne hk₁ hk₂
  have cop : IsCoprime ((9 : ℤ) ^ (R + p)) (2 ^ t) :=
    IsCoprime.pow (⟨1, -4, by norm_num⟩ : IsCoprime (9 : ℤ) 2)
  apply cop.dvd_of_dvd_mul_left
  have eq : (2 : ℤ) ^ t * (2 ^ h * k₁ - k₂) = 9 ^ p * (a₁ - a₂) := by
    rw [mul_sub (9 ^ p), first, second, pow_add]
    ring
  rw [eq, add_comm R p, pow_add]
  exact mul_dvd_mul (dvd_refl _) (dvd_sub hl₁ hl₂)

#print axioms long_return_separation
#print axioms black_successor
#print axioms cluster_gap
end RelaxedCollatz.Hole35Light.ReverseFourier
