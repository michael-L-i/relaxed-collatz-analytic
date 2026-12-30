import Attempts.hole35.MixTelescope
import Attempts.hole35.MixGroups

/-! The finite binary offset laws have consistent, pointwise limiting tables. -/
namespace RelaxedCollatz.Hole35Light.Mix
open Finset ReverseWord ReverseWord.Selected Filter Topology
noncomputable section

theorem law_group (d m a : ℕ) :
    law allWords id d m a = group m d (allWords d) a := by
  simp [law,hits,group,point]

theorem point_split (w : Word) (m a : ℕ) :
    point m w a = point (m+1) w a + point (m+1) w (a+2^m) := by
  let n := 3^w.length*a + num w
  have e : 3^w.length*(a+2^m) + num w = n + 2^m*3^w.length := by unfold n; ring
  unfold point
  rw [e, pow_succ]
  change (if 2^m ∣ n then (1:ℝ) else 0) =
    (if 2^m*2 ∣ n then 1 else 0) + (if 2^m*2 ∣ n + 2^m*3^w.length then 1 else 0)
  by_cases h : 2^m ∣ n
  · obtain ⟨k,hk⟩ := h
    have odd : Odd ((3:ℕ)^w.length) := Odd.pow (by decide : Odd (3:ℕ))
    obtain ⟨b,hb⟩ := odd
    rw [hk,← mul_add,hb]
    simp only [dvd_mul_right,ite_true,Nat.mul_dvd_mul_iff_left (by positivity : 0 < (2:ℕ)^m)]
    split_ifs <;> norm_num <;> omega
  have h1 : ¬ 2^m*2 ∣ n := fun t => h (dvd_trans (dvd_mul_right _ _) t)
  have h2 : ¬ 2^m*2 ∣ n + 2^m*3^w.length := fun t =>
    h ((Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr (dvd_trans (dvd_mul_right _ _) t))
  simp [h,h1,h2]

theorem law_consistent (d : ℕ) : Consistent (law allWords id d) := by
  intro m a _
  simp only [law_group,group,← add_div,← sum_add_distrib]
  exact congrArg (fun t : ℝ => t / 3^d) (sum_congr rfl fun w _ => point_split w m a)

theorem point_stable {m : ℕ} {w : Word} (h : m ≤ bits w) (a : ℕ) (i : Fin 3) :
    point m (i::w) a = point m w a := by
  have hd : 2^m ∣ 2^bits w * offset i := dvd_mul_of_dvd_left (pow_dvd_pow 2 h) _
  have hc : Nat.Coprime (2^m) 3 := (by decide : Nat.Coprime 2 3).pow_left _
  have e : 3^(i::w).length*a + num (i::w) =
      3*(3^w.length*a + num w) + 2^bits w * offset i := by
    rw [List.length_cons,pow_succ,num]; ring
  simp only [point,e,← Nat.dvd_add_iff_left hd, hc.dvd_mul_left]




private theorem branch_error (m a : ℕ) (w : Word) :
    ‖point m (0::w) a + point m (1::w) a + point m (2::w) a - 3*point m w a‖ ≤
      (3 * (2:ℝ)^m) * (1/2:ℝ)^bits w := by
  by_cases h : m ≤ bits w
  · simp only [point_stable h]
    ring_nf
    simp
  have le : (2:ℝ)^bits w ≤ 2^m := pow_le_pow_right₀ (by norm_num) (by omega)
  have big : (3:ℝ) ≤ 3*2^m*(1/2:ℝ)^bits w := by
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    linarith
  have bounds (v : Word) : 0 ≤ point m v a ∧ point m v a ≤ 1 := by
    unfold point; split <;> norm_num
  refine le_trans ?_ big
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith [bounds (0::w),bounds (1::w),bounds (2::w),bounds w]

theorem law_change (m a d : ℕ) :
    dist (law allWords id d m a) (law allWords id (d+1) m a) ≤
      (2:ℝ)^m * (7/12:ℝ)^d := by
  rw [dist_comm,dist_eq_norm,law_group,law_group]
  have diff : group m (d+1) (allWords (d+1)) a - group m d (allWords d) a =
      (∑ w ∈ allWords d, (point m (0::w) a + point m (1::w) a + point m (2::w) a -
        3*point m w a)) / 3^(d+1) := by
    rw [group,group,branch_sum,sum_sub_distrib,← mul_sum,pow_succ (3:ℝ)]
    field_simp
  rw [diff,norm_div,norm_pow,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
  refine (div_le_div_of_nonneg_right ((norm_sum_le _ _).trans
    (sum_le_sum fun w _ => branch_error m a w)) (by positivity : (0:ℝ) ≤ 3^(d+1))).trans_eq ?_
  rw [← mul_sum,(moments d).2.1,pow_succ,show (7/12:ℝ) = (7/4)/3 by norm_num,div_pow ((7:ℝ)/4) 3 d]
  ring

theorem law_limit (m a : ℕ) :
    ∃ t : ℝ, Tendsto (fun d => law allWords id d m a) atTop (𝓝 t) :=
  cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (7/12:ℝ) _ (by norm_num) (law_change m a))

def limitLaw (m a : ℕ) : ℝ := (law_limit m a).choose

theorem law_tendsto (m a : ℕ) :
    Tendsto (fun d => law allWords id d m a) atTop (𝓝 (limitLaw m a)) :=
  (law_limit m a).choose_spec

theorem limit_consistent : Consistent limitLaw := by
  intro m a ha
  exact tendsto_nhds_unique (law_tendsto m a)
    (((law_tendsto (m+1) a).add (law_tendsto (m+1) (a+2^m))).congr'
      (Eventually.of_forall fun d => (law_consistent d m a ha).symm))

#print axioms limit_consistent

theorem limit_period (m a b : ℕ) (e : a ≡ b [MOD 2^m]) :
    limitLaw m a = limitLaw m b := by
  apply tendsto_nhds_unique (law_tendsto m a)
  refine (law_tendsto m b).congr' (Eventually.of_forall fun d => ?_)
  have eq : hits allWords d m a = hits allWords d m b := by
    ext w
    simp only [hits,mem_filter]
    exact and_congr_right fun _ =>
      (((e.mul_left (3^w.length)).add_right (num w)).dvd_iff (dvd_refl _))
  unfold law
  rw [← eq]

theorem limit_nonneg (m a : ℕ) : 0 ≤ limitLaw m a :=
  ge_of_tendsto (law_tendsto m a) (Eventually.of_forall fun _ => by unfold law; positivity)

theorem limit_mass (m : ℕ) : ∑ a ∈ range (2^m), limitLaw m a = 1 := by
  apply tendsto_nhds_unique (tendsto_finsetSum (range (2^m)) fun a _ => law_tendsto m a)
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun d => ?_)
  simp only [law_group,group_mass,all_card,div_self (by positivity : (3:ℝ)^d ≠ 0)]

#print axioms limit_mass
end
end RelaxedCollatz.Hole35Light.Mix
