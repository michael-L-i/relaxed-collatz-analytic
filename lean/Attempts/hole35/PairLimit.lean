import Attempts.hole35.PairState

/-! Fourier coefficients of the actual reverse words. Finite cancellation
and convergence for every binary character, without a stationary law assumption. -/
namespace RelaxedCollatz.Hole35Light.ReverseFourier
open Finset ReverseWord ReverseWord.Selected
noncomputable section

theorem root_lift {m : ℕ} {ξ : ℂ} (hξ : ξ^(2^m) = 1) (d : ℕ) :
    ∃ z : ℂ, z^(2^m) = 1 ∧ ‖z‖ = 1 ∧ (z^(3^d))⁻¹ = ξ := by
  by_cases hm : m = 0
  · subst m
    simp at hξ
    exact ⟨1,by simp [hξ]⟩
  have big : 1 < 2^m := Nat.one_lt_pow hm (by decide)
  obtain ⟨b,_,hb⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    ((by decide : Nat.Coprime 3 2).pow d m) big
  have e : ξ^(3^d*b) = ξ := by
    conv_lhs => rw [← Nat.mod_add_div (3^d*b) (2^m),pow_add,pow_mul,hξ,one_pow,mul_one,hb,pow_one]
  have u : ‖ξ‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg ξ) (by positivity : 2^m ≠ 0)).mp
      (by rw [← norm_pow,hξ,norm_one])
  refine ⟨(ξ^b)⁻¹,?_,?_,?_⟩
  · rw [inv_pow,← pow_mul,mul_comm,pow_mul,hξ,one_pow,inv_one]
  · rw [norm_inv,norm_pow,u,one_pow,inv_one]
  · rw [inv_pow,inv_inv,← pow_mul,mul_comm,e]

theorem actual_cancel {m : ℕ} {ξ : ℂ} (hξ : ξ^(2^m) = 1) (d : ℕ) :
    ∃ x : PairState, x.pairs = d ∧ (x.z^(3^(2*d)))⁻¹ = ξ ∧
      ∀ h k, ‖transform (2*d) m ξ‖ ≤
        ratio^k + miss PairState.white PairState.advance (fun _ => true) h k x := by
  obtain ⟨z,hz,u,e⟩ := root_lift hξ (2*d)
  refine ⟨⟨d,z,u⟩,rfl,e,fun h k => ?_⟩
  rw [← e,transform_eq _ _ hz]
  exact PairState.finite_cancel ⟨d,z,u⟩ h k

private theorem increment {m : ℕ} {z : ℂ} (hz : z^(2^m) = 1) (u : ‖z‖ = 1) (w : Word) :
    ‖z^num (0::w) + z^num (1::w) + z^num (2::w) - 3*(z^3)^num w‖ ≤
      (4 * (2:ℝ)^m) * (1/2:ℝ)^bits w := by
  have eq : z^num (0::w) + z^num (1::w) + z^num (2::w) - 3*(z^3)^num w =
      2*(z^3)^num w * (z^(2^bits w)-1) := by
    norm_num [num,offset,pow_add,pow_mul]
    ring
  rw [eq]
  by_cases h : m ≤ bits w
  · obtain ⟨k,hk⟩ := pow_dvd_pow 2 h
    rw [hk,pow_mul,hz,one_pow,sub_self,mul_zero,norm_zero]
    positivity
  · have t := norm_sub_le (z^(2^bits w)) 1
    rw [norm_pow,u,one_pow,norm_one] at t
    rw [norm_mul,norm_mul,norm_pow,norm_pow,u,one_pow,one_pow,mul_one,Complex.norm_ofNat]
    have a : (2:ℝ)^bits w ≤ 2^m := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right t (show (0:ℝ) ≤ 2^bits w by positivity)]

theorem transform_change {m : ℕ} {ξ : ℂ} (hξ : ξ^(2^m) = 1) (d : ℕ) :
    dist (transform d m ξ) (transform (d+1) m ξ) ≤
      (4 * (2:ℝ)^m / 3) * (7/12:ℝ)^d := by
  obtain ⟨z,hz,u,e⟩ := root_lift hξ (d+1)
  have hz3 : (z^3)^(2^m) = 1 := by rw [← pow_mul,mul_comm,pow_mul,hz,one_pow]
  have e3 : ((z^3)^(3^d))⁻¹ = ξ := by rw [← pow_mul,← pow_succ',e]
  have a := transform_eq d m hz3
  have b := transform_eq (d+1) m hz
  rw [e3] at a
  rw [e] at b
  rw [dist_comm,dist_eq_norm,b,a]
  have diff : poly (d+1) z - poly d (z^3) =
      (∑ w ∈ allWords d, (z^num (0::w) + z^num (1::w) + z^num (2::w) -
        3*(z^3)^num w)) / 3^(d+1) := by
    rw [poly,poly,prepend_sum,sum_sub_distrib,← mul_sum,pow_succ (3:ℂ)]
    field_simp
  rw [diff,norm_div,norm_pow,Complex.norm_ofNat]
  refine (div_le_div_of_nonneg_right ((norm_sum_le _ _).trans
    (sum_le_sum fun w _ => increment hz u w)) (by positivity : (0:ℝ) ≤ 3^(d+1))).trans_eq ?_
  rw [← mul_sum,(moments d).2.1,pow_succ,show (7/12:ℝ) = (7/4)/3 by norm_num,div_pow ((7:ℝ)/4) 3 d]
  ring

theorem transform_limit {m : ℕ} {ξ : ℂ} (hξ : ξ^(2^m) = 1) :
    ∃ t : ℂ, Filter.Tendsto (fun d => transform d m ξ) Filter.atTop (nhds t) :=
  cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (7/12:ℝ) _ (by norm_num) (transform_change hξ))


/-- Twice the precision in digits suffices, uniformly in the character. -/
theorem transform_error {m : ℕ} {ξ t : ℂ} (hξ : ξ^(2^m) = 1)
    (ht : Filter.Tendsto (fun d => transform d m ξ) Filter.atTop (nhds t)) :
    dist (transform (2*m) m ξ) t ≤ (16/5:ℝ) * (49/72:ℝ)^m := by
  have e := dist_le_of_le_geometric_of_tendsto (7/12:ℝ) _
    (by norm_num) (transform_change hξ) ht (2*m)
  refine e.trans_eq ?_
  rw [show (49/72:ℝ) = 2 * (7/12:ℝ)^2 by norm_num, mul_pow,pow_mul]
  ring

/-- The remaining probability is for the explicit finite state process.
No independent selection of the colours is used. -/
theorem limit_cancel {m : ℕ} {ξ t : ℂ} (hξ : ξ^(2^m) = 1)
    (ht : Filter.Tendsto (fun d => transform d m ξ) Filter.atTop (nhds t)) :
    ∃ x : PairState, x.pairs = m ∧ (x.z^(3^(2*m)))⁻¹ = ξ ∧
      ∀ h k, ‖t‖ ≤ ratio^k + miss PairState.white PairState.advance (fun _ => true) h k x
        + (16/5:ℝ) * (49/72:ℝ)^m := by
  obtain ⟨x,p,e,h⟩ := actual_cancel hξ m
  refine ⟨x,p,e,fun i k => ?_⟩
  have g := norm_sub_norm_le t (transform (2*m) m ξ)
  have a := transform_error hξ ht
  rw [dist_comm,dist_eq_norm] at a
  linarith only [g,a,h i k]

#print axioms actual_cancel
#print axioms transform_change
#print axioms transform_limit
#print axioms transform_error
#print axioms limit_cancel
end
end RelaxedCollatz.Hole35Light.ReverseFourier
