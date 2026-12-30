import Attempts.hole35.CoinPoly

/-! Each bit either leaves the remaining ternary precision unchanged
or consumes one trit. The boundary discrepancy therefore contracts. -/
namespace RelaxedCollatz.Hole35Light.Sparse.Coin

theorem poly_one (n : ℕ) : poly n 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [poly,one_pow,one_pow,ih]; norm_num

theorem poly_increment (d m : ℕ) {z : ℂ} (hz : z^(3^m) = 1) (u : ‖z‖ = 1) :
    ‖poly (d+1) z - poly d (z^2)‖ ≤ 2^m * (3/4:ℝ)^d := by
  induction d generalizing z m with
  | zero =>
    norm_num [poly]
    have e : (1 + z)/2 - 1 = (z - 1)/2 := by ring
    rw [e,norm_div,Complex.norm_ofNat]
    apply le_trans _ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := m))
    have h := norm_sub_le z 1
    rw [u,norm_one] at h
    linarith
  | succ d ih =>
    cases m with
    | zero => simp at hz; simp [hz,poly_one]; positivity
    | succ m =>
      have h := ih (m+1) hz u
      rw [pow_succ',pow_mul] at hz
      have g := ih m hz (by rw [norm_pow,u,one_pow])
      have e : poly (d+1+1) z - poly (d+1) (z^2) =
          ((poly (d+1) z - poly d (z^2)) +
          z^(2^(d+1)) * (poly (d+1) (z^3) - poly d ((z^3)^2))) / 2 := by
        conv_lhs => lhs; rw [poly]
        conv_lhs => rhs; rw [poly]
        rw [pow_succ' (2:ℕ) d,pow_mul,show (z^2)^3 = (z^3)^2 by ring]
        ring
      rw [e,norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num)]
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_pow,u,one_pow,one_mul]
      apply (add_le_add h g).trans_eq
      rw [pow_succ,pow_succ]
      ring

#print axioms poly_increment
end RelaxedCollatz.Hole35Light.Sparse.Coin
