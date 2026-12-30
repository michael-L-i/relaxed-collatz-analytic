import Attempts.hole35.CoinMixDiscard

/-! Coin prefix and Hamming weight thresholds. -/

namespace RelaxedCollatz.Hole35Light.Sparse.Coin
open Filter Mix
noncomputable section

def depth (n : ℕ) := Nat.log 2 (3^n)

theorem depth_bounds (n : ℕ) :
    3^n ≤ 2*2^depth n ∧ 2^depth n ≤ 3^n ∧ 5*depth n ≤ 8*n := by
  have h : 2^depth n ≤ 3^n := Nat.pow_log_le_self _ (by positivity)
  refine ⟨?_,h,?_⟩
  · rw [← pow_succ']
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (3^n)).le
  · apply (pow_le_pow_iff_right₀ (by decide : 1 < (3:ℕ))).mp
    rw [pow_mul,mul_comm 8 n,pow_mul]
    apply le_trans _ (Nat.pow_le_pow_left h 8)
    rw [← pow_mul 2,mul_comm (depth n),pow_mul]
    exact Nat.pow_le_pow_left (by decide) _

def cutoff (n : ℕ) := (19*n+19)/20

theorem cost_decay (n : ℕ) :
    (3/2:ℝ)^depth n/2^cutoff n ≤ (999/1000:ℝ)^n := by
  have h := (depth_bounds n).2.2
  have g : 19*n ≤ cutoff n * 20 := by unfold cutoff; omega
  apply le_of_pow_le_pow_left₀ (by norm_num : 20 ≠ (0:ℕ)) (by positivity)
  rw [div_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm n 20,pow_mul (999/1000:ℝ)]
  refine le_trans (div_le_div₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3/2)
    (show depth n * 20 ≤ 32*n by omega)) (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) g)) ?_
  rw [pow_mul,pow_mul,← div_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _


theorem cost_threshold (A : ℕ) :
    ∃ L : ℕ, ∀ n ≥ L, (3/2:ℝ)^depth n/2^cutoff n ≤ 1/(n:ℝ)^A := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one A
    (by norm_num : (0:ℝ) ≤ 999/1000) (by norm_num)
  obtain ⟨L,hL⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
  refine ⟨L+1, fun n hn => (cost_decay n).trans ?_⟩
  have hn' : 0 < n := by omega
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact (hL n (by omega)).le

#print axioms cost_threshold
end
end RelaxedCollatz.Hole35Light.Sparse.Coin
