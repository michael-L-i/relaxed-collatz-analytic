import Attempts.hole35.CoinMoments
import Attempts.hole35.CoinLaw

/-! Every fixed ternary bin stabilizes in probability as the coin depth grows. -/
namespace RelaxedCollatz.Hole35Light.Sparse.Coin
open Finset Filter Topology
noncomputable section

theorem point_stable {m : ℕ} {w : Word} (h : m ≤ ones w) (a : ℕ) (i : Fin 2) :
    point m (i::w) a = point m w a := by
  have hd : 3^m ∣ i.val * 3^ones w := dvd_mul_of_dvd_right (pow_dvd_pow 3 h) _
  have e : 2*num w + i.val * 3^ones w ≡ 2*num w [MOD 3^m] := by
    simp [Nat.ModEq,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd]
  have c : Nat.Coprime (3^m) 2 := (by decide : Nat.Coprime 3 2).pow_left _
  unfold point
  rw [List.length_cons,pow_succ',mul_assoc,num]
  exact if_congr ⟨fun t => Nat.ModEq.cancel_left_of_coprime c (t.trans e),
    fun t => (t.mul_left 2).trans e.symm⟩ rfl rfl

private theorem branch_error (m a : ℕ) (w : Word) :
    ‖point m (0::w) a + point m (1::w) a - 2*point m w a‖ ≤
      (2 * (2:ℝ)^m) * (1/2:ℝ)^ones w := by
  by_cases h : m ≤ ones w
  · simp only [point_stable h,two_mul,sub_self,norm_zero]; positivity
  have le : (2:ℝ)^ones w ≤ 2^m := pow_le_pow_right₀ (by norm_num) (by omega)
  have big : (2:ℝ) ≤ 2*2^m*(1/2:ℝ)^ones w := by
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    linarith
  refine le_trans ?_ big
  unfold point
  split_ifs <;> norm_num

theorem law_change (m a d : ℕ) :
    dist (law d m a) (law (d+1) m a) ≤ (2:ℝ)^m * (3/4:ℝ)^d := by
  rw [dist_comm,dist_eq_norm]
  have e : law (d+1) m a - law d m a =
      (∑ w ∈ words d, (point m (0::w) a + point m (1::w) a -
        2*point m w a)) / 2^(d+1) := by
    rw [law,law,sum_words,sum_sub_distrib,← mul_sum,pow_succ (2:ℝ)]
    field_simp
  rw [e,norm_div,norm_pow,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  refine (div_le_div_of_nonneg_right ((norm_sum_le _ _).trans
    (sum_le_sum fun w _ => branch_error m a w)) (by positivity : (0:ℝ) ≤ 2^(d+1))).trans_eq ?_
  rw [← mul_sum,ones_moment,pow_succ,show (3/4:ℝ) = (1+1/2)/2 by norm_num,
    div_pow (1+1/2:ℝ) 2 d]
  ring

theorem law_limit (m a : ℕ) :
    ∃ t : ℝ, Tendsto (fun d => law d m a) atTop (𝓝 t) :=
  cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (3/4:ℝ) _ (by norm_num) (law_change m a))

def limitLaw (m a : ℕ) : ℝ := (law_limit m a).choose

theorem law_tendsto (m a : ℕ) :
    Tendsto (fun d => law d m a) atTop (𝓝 (limitLaw m a)) :=
  (law_limit m a).choose_spec

def density (m a : ℕ) : ℝ := 3^m * limitLaw m a

#print axioms law_limit

theorem limit_period (m a b : ℕ) (e : a ≡ b [MOD 3^m]) :
    limitLaw m a = limitLaw m b := by
  apply tendsto_nhds_unique (law_tendsto m a)
  refine (law_tendsto m b).congr' (Eventually.of_forall fun d => ?_)
  unfold law
  congr 1
  apply sum_congr rfl
  intro w _
  unfold point
  have h := e.mul_left (2^w.length)
  exact if_congr ⟨fun t => h.trans t,fun t => h.symm.trans t⟩ rfl rfl

theorem density_period (m a b : ℕ) (e : a ≡ b [MOD 3^m]) :
    density m a = density m b := by rw [density,density,limit_period m a b e]

theorem limit_nonneg (m a : ℕ) : 0 ≤ limitLaw m a := by
  apply ge_of_tendsto (law_tendsto m a)
  apply Eventually.of_forall
  intro d
  unfold law
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro w _
  unfold point
  split <;> norm_num

theorem density_nonneg (m a : ℕ) : 0 ≤ density m a :=
  mul_nonneg (by positivity) (limit_nonneg m a)

end
end RelaxedCollatz.Hole35Light.Sparse.Coin
