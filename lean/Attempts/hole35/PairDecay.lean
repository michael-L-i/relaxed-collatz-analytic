import Attempts.hole35.PairCertificate
import Attempts.hole35.PairLimit
import Mathlib.Analysis.SpecificLimits.Normed

/-! Decay for limiting and finite characters of exact binary order. -/
namespace RelaxedCollatz.Hole35Light.ReverseFourier
open Filter Topology

private theorem order_succ {m : ℕ} {z : ℂ} (hz : z ^ (2 ^ m) = -1) :
    z ^ (2 ^ (m + 1)) = 1 := by
  rw [pow_succ, pow_mul, hz]
  norm_num

theorem limit_decay (A : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (m : ℕ) (ξ t : ℂ), ξ ^ (2 ^ m) = -1 →
      Tendsto (fun d => transform d (m + 1) ξ) atTop (𝓝 t) →
      ‖t‖ ≤ C / ((m+1:ℕ):ℝ)^A := by
  obtain ⟨C, hC, bound⟩ := PairState.decay A
  refine ⟨C, hC, fun m ξ t hξ ht => ?_⟩
  have he : Tendsto (fun d : ℕ => 2 * d) atTop atTop :=
    tendsto_atTop_mono (fun d => show d ≤ 2 * d by omega) tendsto_id
  have hr := ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 49/144) (by norm_num)).const_mul ((2:ℝ)^(m+1))).const_add
        (C / ((m+1:ℕ):ℝ)^A)
  rw [mul_zero, add_zero] at hr
  apply le_of_tendsto_of_tendsto (ht.comp he).norm hr
  filter_upwards with d
  obtain ⟨z,hz,u,e⟩ := root_lift (order_succ hξ) (2*d)
  have ex : (PairState.mk d z u).Exact (m + 1) := by
    refine ⟨hz, fun j hj hj' => ?_⟩
    change z ^ (2 ^ j) = 1 at hj'
    obtain ⟨k,hk⟩ := pow_dvd_pow 2 (Nat.le_of_lt_succ hj)
    rw [← e, inv_pow, ← pow_mul, mul_comm, pow_mul, hk, pow_mul, hj'] at hξ
    norm_num at hξ
  change ‖transform (2*d) (m+1) ξ‖ ≤ _
  rw [← e, transform_eq _ _ hz]
  exact bound ⟨d,z,u⟩ (m+1) ex (by omega)

#print axioms limit_decay

theorem transform_decay (A : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (l m : ℕ) (ξ : ℂ), ξ ^ (2 ^ m) = -1 →
      2 * (m + 1) ≤ l → ‖transform l (m + 1) ξ‖ ≤ C / ((m+1:ℕ):ℝ)^A := by
  obtain ⟨C,hC,lim⟩ := limit_decay A
  have th := (tendsto_pow_const_mul_const_pow_of_lt_one A
    (by norm_num : (0:ℝ) ≤ 49/72) (by norm_num)).const_mul (16/5:ℝ)
  obtain ⟨K,hK⟩ := th.bddAbove_range
  have nn : 0 ≤ K := le_trans (by positivity : (0:ℝ) ≤ 16/5 * ((1:ℝ)^A * (49/72)^1))
    (by simpa using hK (Set.mem_range_self 1))
  refine ⟨C+K, by linarith, fun l m ξ hξ hl => ?_⟩
  obtain ⟨t,ht⟩ := transform_limit (order_succ hξ)
  have err : dist (transform l (m+1) ξ) t ≤ (16/5:ℝ) * (49/72)^(m+1) := by
    refine (dist_le_of_le_geometric_of_tendsto (7/12:ℝ) _
      (by norm_num) (transform_change (order_succ hξ)) ht l).trans ?_
    have le := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 7/12) (by norm_num) hl
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left le
      (by positivity : 0 ≤ 4 * (2:ℝ)^(m+1) / 3)) (by norm_num : (0:ℝ) ≤ 1 - 7/12)).trans_eq
    rw [show (49/72:ℝ) = 2 * (7/12:ℝ)^2 by norm_num, mul_pow, pow_mul]
    ring
  have err' : (16/5:ℝ) * (49/72)^(m+1) ≤ K / ((m+1:ℕ):ℝ)^A := by
    rw [le_div_iff₀ (by positivity),mul_assoc,mul_comm ((49/72:ℝ)^(m+1))]
    exact hK (Set.mem_range_self (m+1))
  rw [add_div]
  rw [dist_eq_norm] at err
  linarith only [norm_sub_norm_le (transform l (m+1) ξ) t,lim m ξ t hξ ht,err,err']

theorem poly_decay (A : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (l m : ℕ) (z : ℂ), z ^ (2 ^ m) = -1 →
      2 * (m + 1) ≤ l → ‖poly l z‖ ≤ C / ((m+1:ℕ):ℝ)^A := by
  obtain ⟨C, hC, bound⟩ := transform_decay A
  refine ⟨C,hC,fun l m z hz hl => ?_⟩
  rw [← transform_eq l (m+1) (order_succ hz)]
  apply bound _ _ _ _ hl
  rw [inv_pow,← pow_mul,mul_comm,pow_mul,hz,(show Odd (3^l:ℕ) from (by decide : Odd 3).pow).neg_one_pow]
  norm_num

#print axioms transform_decay
#print axioms poly_decay
end RelaxedCollatz.Hole35Light.ReverseFourier
