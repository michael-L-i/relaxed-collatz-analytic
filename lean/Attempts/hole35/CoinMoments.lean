import Attempts.hole35.CoinWords

namespace RelaxedCollatz.Hole35Light.Sparse.Coin
open Finset

theorem ones_moment (d : ℕ) (r : ℝ) : (∑ w ∈ words d, r^ones w) = (1+r)^d := by
  induction d with
  | zero => simp [words,ones]
  | succ d ih =>
    rw [sum_words]
    simp [ones,pow_succ,sum_add_distrib,← sum_mul,ih,mul_add]

theorem num_sum (d : ℕ) : (∑ w ∈ words d, (num w:ℝ)) ≤ d * (4:ℝ)^d := by
  induction d with
  | zero => simp [words,num]
  | succ d ih =>
    rw [sum_words]
    norm_num [num,sum_add_distrib,← mul_sum,ones_moment,pow_succ]
    linarith only [ih,show (0:ℝ) ≤ 4^d by positivity]

#print axioms num_sum
end RelaxedCollatz.Hole35Light.Sparse.Coin
