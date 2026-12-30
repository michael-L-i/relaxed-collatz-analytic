import Attempts.hole35.CoinGap
open Finset
namespace RelaxedCollatz.Hole35Light.Sparse.Coin

/-- The black initial odd residue is 4^r u. This predicate only uses the
    consumption d, not the order of the updates. -/
def eligible (m r p R : ℕ) (u : ℤ) (d : ℕ) : Prop :=
  d ≤ m ∧ 5 * d ≤ 6 * r ∧ ∃ a : ℤ, 1000 * |a| ≤ 3 ^ (m - d) ∧ 4 ^ R ∣ a ∧
    (3 : ℤ) ^ (m - d) ∣ 4 ^ (r + p) * a - 4 ^ r * u

theorem lift_return {m r p R d : ℕ} {u : ℤ}
    (black : 1000 * |4 ^ r * u| ≤ 3 ^ m) (hd : eligible m r p R u d) :
    ∃ a k : ℤ, 4 ^ p * a = u + k * 3 ^ (m - d) ∧ 4 ^ R ∣ a ∧ |k| ≤ 2 * 4 ^ p := by
  obtain ⟨hdm, hdr, a, ha, hr, h⟩ := hd
  have cop : IsCoprime ((3 : ℤ) ^ (m-d)) (4 ^ r) :=
    IsCoprime.pow (⟨-1, 1, by norm_num⟩ : IsCoprime (3 : ℤ) 4)
  rw [pow_add, mul_assoc, ← mul_sub] at h
  obtain ⟨k, hk⟩ := cop.dvd_of_dvd_mul_left h
  refine ⟨a, k, by linarith, hr, ?_⟩
  have hpow : (3 : ℤ)^d ≤ 4^r := by
    apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by positivity)
    rw [← pow_mul, ← pow_mul,mul_comm d 5,mul_comm r 5]
    refine (pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 3) hdr).trans ?_
    rw [pow_mul,pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hu : |u| ≤ 3^(m-d) := by
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℤ) < 4^r)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 4^r)] at black
    calc
      (4 : ℤ)^r * |u| ≤ 3^m := by
        have hp : 0 ≤ (4 : ℤ)^r * |u| := by positivity
        omega
      _ = 3^d * 3^(m-d) := by rw [← pow_add, Nat.add_sub_of_le hdm]
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℤ) < 3^(m-d))
  rw [← abs_of_pos (by positivity : (0 : ℤ) < 3^(m-d))] -- both sides
  rw [← abs_mul, ← hk, abs_of_pos (by positivity : (0 : ℤ) < 3^(m-d))]
  calc
    _ ≤ |4^p * a| + |u| := abs_sub _ _
    _ ≤ 4^p * 3^(m-d) + 4^p * 3^(m-d) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 4^p)]
      exact add_le_add (mul_le_mul_of_nonneg_left (by omega) (by positivity))
        (hu.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))))
    _ = _ := by ring

theorem eligible_gap {m r p R i j : ℕ} {u : ℤ} (hp : 1 ≤ p) (hR : 1 ≤ R)
    (hu : ¬ (4 : ℤ) ∣ u) (black : 1000 * |4 ^ r * u| ≤ 3 ^ m)
    (hi : eligible m r p R u i) (hj : eligible m r p R u j)
    (hij : i ≤ j) (h : j - i ≤ R) : j - i ≤ 4 * (p + 1) := by
  obtain ⟨a, k, hk, ha, hb⟩ := lift_return black hi
  obtain ⟨b, l, hl, hc, hd⟩ := lift_return black hj
  rw [show m - i = m - j + (j - i) by have := hj.1; omega] at hk
  exact long_return_separation hR h hp hu hk hl ha hc hb hd

private theorem averaging (f : ℕ → ℝ) (i R : ℕ) :
    (R : ℝ) * f i ≤ ∑ j ∈ Ico i (i+R), (f j + R * |f (j+1) - f j|) := by
  let v := ∑ j ∈ Ico i (i+R), |f (j+1) - f j|
  have h : ∀ j ∈ Ico i (i+R), f i ≤ f j + v := by
    intro j hj
    obtain ⟨hij,hj'⟩ := mem_Ico.mp hj
    have hv : f i - f j ≤ v := by
      calc
        _ ≤ |f j - f i| := by rw [abs_sub_comm]; exact le_abs_self _
        _ = |∑ k ∈ Ico i j, (f (k+1) - f k)| := by rw [sum_Ico_sub f hij]
        _ ≤ ∑ k ∈ Ico i j, |f (k+1) - f k| := abs_sum_le_sum_abs _ _
        _ ≤ v := sum_le_sum_of_subset_of_nonneg (by
          intro k hk; simp only [mem_Ico] at hk ⊢; omega) (fun _ _ _ => abs_nonneg _)
    linarith
  have hs := sum_le_sum h
  rw [sum_add_distrib, ← mul_sum]
  simpa only [sum_add_distrib, sum_const, Nat.card_Ico, Nat.add_sub_cancel_left,
    nsmul_eq_mul, v] using hs

theorem return_mass {m r p R : ℕ} {u : ℤ} (hp : 1 ≤ p) (hR : 1 ≤ R)
    (hu : ¬ (4 : ℤ) ∣ u) (black : 1000 * |4 ^ r * u| ≤ 3 ^ m)
    (s : Finset ℕ) (he : ∀ i ∈ s, eligible m r p R u i)
    (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hm : ∑ j ∈ range (m+R), f j ≤ 1) :
    ∑ i ∈ s, f i ≤ ((4 * (p + 1) + 1 : ℕ) : ℝ) *
      (1 / R + ∑ j ∈ range (m+R), |f (j+1) - f j|) := by
  let B := 4 * (p+1) + 1
  let g := fun j => f j + R * |f (j+1) - f j|
  have bound (j : ℕ) : #(s.filter (fun i => j ∈ Ico i (i+R))) ≤ B := by
    let t := s.filter (fun i => j ∈ Ico i (i+R))
    by_cases ht : t.Nonempty
    · let l := t.min' ht
      have hl : l ∈ t := min'_mem _ ht
      have sub : t ⊆ Icc l (l + 4 * (p+1)) := by
        intro i hi
        have hli : l ≤ i := min'_le t i hi
        obtain ⟨hil, hij⟩ := mem_filter.mp hi
        obtain ⟨hll, hlj⟩ := mem_filter.mp hl
        have hgap := eligible_gap hp hR hu black (he _ hll) (he _ hil) hli
          (by simp only [mem_Ico] at hij hlj; omega)
        rw [mem_Icc]
        omega
      exact (card_le_card sub).trans (by rw [Nat.card_Icc]; unfold B; omega)
    · change t.card ≤ B
      simp [not_nonempty_iff_eq_empty.mp ht]
  have hm' : (R : ℝ) * ∑ i ∈ s, f i ≤ (B : ℝ) * (1 + R *
      ∑ j ∈ range (m+R), |f (j+1) - f j|) := by
    calc
      _ ≤ ∑ i ∈ s, ∑ j ∈ Ico i (i+R), g j := by
        rw [mul_sum]
        exact sum_le_sum fun i _ => averaging f i R
      _ = ∑ i ∈ s, ∑ j ∈ range (m+R), if j ∈ Ico i (i+R) then g j else 0 := by
        refine sum_congr rfl fun i hi => ?_
        rw [← sum_filter]
        have := (he i hi).1
        congr 1
        ext j
        simp only [mem_Ico, mem_filter, mem_range]
        omega
      _ ≤ ∑ j ∈ range (m+R), (B : ℝ) * g j := by
        rw [sum_comm]
        refine sum_le_sum fun j _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast bound j)
          (add_nonneg (hf j) (by positivity))
      _ ≤ _ := by
        unfold g
        rw [← mul_sum, sum_add_distrib, ← mul_sum]
        exact mul_le_mul_of_nonneg_left (add_le_add hm le_rfl) (by positivity)
  have hr : 0 < (R : ℝ) := by exact_mod_cast hR
  apply le_of_mul_le_mul_left _ hr
  refine hm'.trans_eq ?_
  unfold B
  field_simp

#print axioms return_mass
end RelaxedCollatz.Hole35Light.Sparse.Coin
