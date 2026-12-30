import Attempts.hole35.CoinRetain

/-! The mass lost to the upper tails sums to at most one half. -/
namespace RelaxedCollatz.Hole35Light.Sparse.Coin.Retain
open Finset

set_option exponentiation.threshold 600 in
theorem reject (j : ℕ) :
    1 - ((accepted j).card:ℝ) / 2 ^ b j ≤ (1/2:ℝ) ^ (j+2) := by
  have pay (w : Word) : (1:ℝ) ≤ (if ones w ≤ 300*(j+1) then (1:ℝ) else 0) +
      (3/2:ℝ)^ones w / (3/2:ℝ)^(300*(j+1)) := by
    split
    · exact le_add_of_nonneg_right (by positivity)
    · rename_i hn
      rw [zero_add, one_le_div (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h := sum_le_sum (s := words (b j)) fun w _ => pay w
  rw [sum_const,nsmul_eq_mul,mul_one,card_words,Nat.cast_pow,Nat.cast_ofNat,
    sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one,← sum_div,ones_moment] at h
  have e : 1 - ((accepted j).card:ℝ) / 2 ^ b j ≤
      ((1+3/2:ℝ)^(b j) / (3/2)^(300*(j+1))) / 2^(b j) := by
    rw [sub_le_iff_le_add, ← add_div, one_le_div (by positivity), add_comm]
    exact h
  apply e.trans
  rw [show b j = 500*(j+1) by unfold b; omega,pow_mul,pow_mul,pow_mul,← div_pow,← div_pow]
  refine le_trans (b := ((1/2:ℝ)^2)^(j+1)) ?_ ?_
  · exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  · rw [← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

theorem law_step (j : ℕ) :
    ((Γ (j+1)).card:ℝ) / 2 ^ d (j+1) =
      ((accepted j).card:ℝ) / 2 ^ b j * (((Γ j).card:ℝ) / 2 ^ d j) := by
  rw [Γ, card_image_of_injOn (join_inj j),card_product,Nat.cast_mul,d,pow_add,mul_div_mul_comm]

theorem mass (j : ℕ) : 1/2 ≤ ((Γ j).card:ℝ) / 2 ^ d j := by
  suffices h : 1/2 + (1/2:ℝ)^(j+1) ≤ ((Γ j).card:ℝ) / 2 ^ d j from
    (le_add_of_nonneg_right (by positivity)).trans h
  induction j with
  | zero => norm_num [Γ,d]
  | succ j ih =>
    rw [law_step]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by positivity :
      (0:ℝ) ≤ ((accepted j).card:ℝ) / 2 ^ b j))
    have e := sub_le_comm.mp (reject j)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right e (by positivity :
      (0:ℝ) ≤ 1/2 + (1/2:ℝ)^(j+1)))
    rw [pow_succ (1/2:ℝ) (j+1)]
    have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num) (by omega : 1 ≤ j+1)
    rw [pow_one] at h
    nlinarith [show 0 ≤ (1/2:ℝ)^(j+1) by positivity]

#print axioms mass
end RelaxedCollatz.Hole35Light.Sparse.Coin.Retain
