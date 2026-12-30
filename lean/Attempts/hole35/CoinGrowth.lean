import Attempts.hole35.CoinRun
import Mathlib.Analysis.SpecificLimits.Normed

/-! Uniform exponential decay of the high-consumption error after multiplying
by the polynomial scale. Taking the 30th power accounts for both roundings. -/
namespace RelaxedCollatz.Hole35Light.Sparse.Coin.PairState
open Filter Topology

private theorem tail_rate (P m h : ℕ) (ht : 6 * h ≤ 5 * m + 6 * P) :
    1 / (4/3:ℝ) ^ (9 * m / 10) * (49/36:ℝ) ^ h ≤
      (4/3) * (49/36:ℝ) ^ P * (999/1000:ℝ) ^ m := by
  have e : (49/36:ℝ)^25 ≤ (4/3)^27 * (999/1000:ℝ)^30 := by norm_num
  apply le_of_pow_le_pow_left₀ (by decide : (30:ℕ) ≠ 0) (by positivity)
  rw [one_div, inv_mul_eq_div, div_pow, div_le_iff₀ (by positivity)]
  calc
    _ = (49/36:ℝ) ^ (h * 30) := by rw [pow_mul]
    _ ≤ (49/36:ℝ) ^ (25 * m + P * 30) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = ((49/36:ℝ)^25)^m * ((49/36:ℝ)^P)^30 := by rw [pow_add,pow_mul,pow_mul]
    _ ≤ ((4/3)^27 * (999/1000:ℝ)^30)^m * ((49/36:ℝ)^P)^30 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) e m) (by positivity)
    _ = (4/3)^(27*m) * ((999/1000:ℝ)^m)^30 * ((49/36:ℝ)^P)^30 := by
      rw [mul_pow,← pow_mul,← pow_mul,mul_comm 30 m,pow_mul (999/1000:ℝ)]
    _ ≤ (4/3)^(30+(9*m/10)*30) * ((999/1000:ℝ)^m)^30 * ((49/36:ℝ)^P)^30 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ = _ := by rw [pow_add, pow_mul,mul_pow,mul_pow]; ring

theorem tail_small (A P : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ M : ℕ, ∀ m h : ℕ, M ≤ m → 6 * h ≤ 5 * m + 6 * P →
      (m:ℝ)^A * ((1:ℝ)/(4/3)^(9*m/10) * (49/36:ℝ)^h) ≤ ε := by
  have c := (tendsto_pow_const_mul_const_pow_of_lt_one A
    (by norm_num : (0:ℝ) ≤ 999/1000) (by norm_num)).const_mul ((4/3)*(49/36:ℝ)^P)
  rw [mul_zero] at c
  obtain ⟨M,hM⟩ := eventually_atTop.mp (c.eventually (gt_mem_nhds he))
  refine ⟨M,fun m h hm ht => ?_⟩
  refine (mul_le_mul_of_nonneg_left (tail_rate P m h ht) (by positivity : (0:ℝ) ≤ m^A)).trans ?_
  rw [mul_left_comm]
  exact (hM m hm).le

#print axioms tail_small
end RelaxedCollatz.Hole35Light.Sparse.Coin.PairState

namespace RelaxedCollatz.Hole35Light.Sparse.Coin.PairState
open Filter Topology

theorem short_small (A P : ℕ) {ε : ℝ} (_he : 0 < ε) (hl : ratio < 1 - ε) :
    ∃ M : ℕ, ∀ m h : ℕ, M ≤ m → h ≤ P →
      ratio * (m : ℝ) ^ A ≤ (1 - ε) * ((m - 4 * h : ℕ) : ℝ) ^ A := by
  have c := (((tendsto_const_div_atTop_nhds_zero_nat (4 * (P : ℝ))).const_sub 1).pow A).const_mul (1 - ε)
  rw [sub_zero, one_pow, mul_one] at c
  obtain ⟨M,hM⟩ := eventually_atTop.mp (c.eventually (lt_mem_nhds hl))
  refine ⟨M + 4 * P + 1,fun m h hm hh => ?_⟩
  have e : ratio ≤ (1 - ε) * (1 - 4 * (P : ℝ) / m)^A := (hM m (by omega)).le
  have mp : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  refine (mul_le_mul_of_nonneg_right e (by positivity : (0:ℝ) ≤ m ^ A)).trans ?_
  rw [mul_assoc, ← mul_pow, sub_mul _ _ (m:ℝ), one_mul, div_mul_cancel₀ _ mp.ne']
  apply mul_le_mul_of_nonneg_left _ (ratio_mem.1.trans hl).le
  rw [Nat.cast_sub (by omega : 4 * h ≤ m), Nat.cast_mul, Nat.cast_ofNat]
  have l : 4 * (P:ℝ) ≤ m := by exact_mod_cast (by omega : 4 * P ≤ m)
  apply pow_le_pow_left₀ (sub_nonneg.mpr l)
  gcongr

#print axioms short_small
end RelaxedCollatz.Hole35Light.Sparse.Coin.PairState
