import Attempts.hole35.MixCap

namespace RelaxedCollatz.Hole35Light.Mix
open Finset ReverseWord ReverseWord.Selected ReverseFourier
noncomputable section

abbrev keep (k B t : ℕ) (w : Word) := bits w ≤ t ∧ num w ≤ 3^k*B

def discarded (k B t : ℕ) := (allWords k).filter (fun w => ¬ keep k B t w)

theorem discarded_mass (k B t : ℕ) (hb : 0 < B) :
    ((discarded k B t).card:ℝ) / 3^k ≤ (7/3:ℝ)^k/2^t + 1/B := by
  have pay (w : Word) : (if ¬ keep k B t w then (1:ℝ) else 0) ≤
      2^bits w / 2^t + (num w:ℝ) / (3^k*B) := by
    split
    · rename_i hn
      by_cases h : bits w ≤ t
      · have big : (3:ℝ)^k*B ≤ num w := by exact_mod_cast le_of_not_ge (fun e => hn ⟨h,e⟩)
        exact le_add_of_nonneg_of_le (by positivity) ((one_le_div (by positivity)).mpr big)
      · apply le_add_of_le_of_nonneg _ (by positivity)
        rw [one_le_div (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
    · positivity
  have h := sum_le_sum (s := allWords k) fun w _ => pay w
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,← sum_div,
    ← sum_div,(moments k).1] at h
  have hn : (∑ w ∈ allWords k, (num w:ℝ)) ≤ 3^k*3^k := by
    rw [← mul_pow,show (3:ℝ)*3=9 by norm_num,← (moments k).2.2]
    exact le_add_of_nonneg_right (by positivity)
  refine (div_le_div_of_nonneg_right (h.trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right hn (by positivity)))) (by positivity)).trans ?_
  rw [div_pow]
  exact le_of_eq (by field_simp)

theorem deviation_le_mass {N : ℕ} {f : ℕ → ℝ} (hn : ∀ a, 0 ≤ f a) :
    deviation N f ≤ ∑ a ∈ range (2*N), f a := by
  rw [deviation,two_mul,sum_range_add,sum_range_add,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨u,v⟩ := diff_pair f (mem_range.mp ha)
  rw [add_comm N a,u,v,abs_div,abs_div,abs_sub_comm (f (a+N)),abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [abs_sub (f a) (f (a+N)),abs_of_nonneg (hn a),abs_of_nonneg (hn (a+N))]

theorem discarded_bound (m k l B t : ℕ) (hb : 0 < B) :
    deviation (2^m) (full (m+1) k l (discarded k B t)) ≤ (7/3:ℝ)^k/2^t + 1/B := by
  refine (deviation_le_mass (fun _ => by unfold full point; positivity)).trans ?_
  rw [← pow_succ',full_mass]
  exact discarded_mass k B t hb

#print axioms discarded_bound
end
end RelaxedCollatz.Hole35Light.Mix
