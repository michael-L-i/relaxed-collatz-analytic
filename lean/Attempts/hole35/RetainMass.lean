import Attempts.hole35.Retain

/-! The rejection budget sums to at most one half over all cuts. -/
namespace RelaxedCollatz.Hole35Light.ReverseWord.Selected.Retain
open Finset

theorem reject (j : ℕ) :
    1 - ((accepted j).card:ℝ) / 3 ^ b j ≤ (1/2:ℝ) ^ (j+2) := by
  have pay (w : Word) : (1:ℝ) ≤ (if ok j w then (1:ℝ) else 0) +
      (2^(32*(j+1)) * (1/2:ℝ)^bits w + 2^bits w / 2^(96*(j+1))) := by
    split
    · exact le_add_of_nonneg_right (by positivity)
    · rename_i hn
      unfold ok at hn
      rw [zero_add]
      by_cases h : bits w ≤ 96*(j+1)
      · apply le_add_of_le_of_nonneg _ (by positivity)
        rw [div_pow,one_pow,← mul_div_assoc,mul_one,one_le_div (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      · apply le_add_of_nonneg_of_le (by positivity)
        rw [one_le_div (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h := sum_le_sum (s := allWords (b j)) fun w _ => pay w
  rw [sum_const,nsmul_eq_mul,mul_one,all_card,sum_add_distrib,← sum_filter,
    sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,← mul_sum,
    ← sum_div,(moments _).1,(moments _).2.1] at h
  have e : 1 - ((accepted j).card:ℝ) / 3 ^ b j ≤
      (2^(32*(j+1)) * (7/4:ℝ)^(b j) + 7^(b j) / 2^(96*(j+1))) / 3^(b j) := by
    rw [sub_le_iff_le_add, ← add_div, one_le_div (by positivity), add_comm]
    exact h
  apply e.trans
  rw [show b j = 64*(j+1) by unfold b; omega]
  rw [add_div,pow_mul,pow_mul,pow_mul,pow_mul,pow_mul,← mul_pow,← div_pow,← div_pow,← div_pow]
  apply le_trans (b := (1/8:ℝ)^(j+1) + (1/8:ℝ)^(j+1))
  · exact add_le_add (pow_le_pow_left₀ (by positivity) (by norm_num) _)
      (pow_le_pow_left₀ (by positivity) (by norm_num) _)
  rw [pow_succ,pow_succ (1/2:ℝ),pow_succ (1/2:ℝ)]
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num : (1/8:ℝ) ≤ 1/2) j]

#print axioms reject

theorem join_inj (j : ℕ) :
    Set.InjOn (fun uw : Word × Word => uw.1 ++ uw.2) ↑(accepted j ×ˢ Γ j) := by
  rintro ⟨u,w⟩ hu ⟨v,z⟩ hv he
  simp only [mem_coe, mem_product, accepted, mem_filter] at hu hv
  change u ++ w = v ++ z at he
  have e : u.length = v.length := (all_len hu.1.1).trans (all_len hv.1.1).symm
  exact Prod.ext (List.append_inj he e).1 (List.append_inj he e).2

theorem law_step (j : ℕ) :
    law Γ d (j+1) 0 0 = ((accepted j).card:ℝ) / 3 ^ b j * law Γ d j 0 0 := by
  simp only [law,hits,pow_zero,one_dvd,filter_true]
  rw [Γ, card_image_of_injOn (join_inj j),card_product,Nat.cast_mul,d,pow_add,mul_div_mul_comm]

theorem mass (j : ℕ) : 1/2 ≤ law Γ d j 0 0 := by
  suffices h : 1/2 + (1/2:ℝ)^(j+1) ≤ law Γ d j 0 0 from
    (le_add_of_nonneg_right (by positivity)).trans h
  induction j with
  | zero => norm_num [law,hits,Γ,d]
  | succ j ih =>
    rw [law_step]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by positivity :
      (0:ℝ) ≤ ((accepted j).card:ℝ) / 3 ^ b j))
    have e := sub_le_comm.mp (reject j)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right e (by positivity :
      (0:ℝ) ≤ 1/2 + (1/2:ℝ)^(j+1)))
    rw [pow_succ (1/2:ℝ) (j+1)]
    have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num) (by omega : 1 ≤ j+1)
    rw [pow_one] at h
    nlinarith [show 0 ≤ (1/2:ℝ)^(j+1) by positivity]

#print axioms mass
end RelaxedCollatz.Hole35Light.ReverseWord.Selected.Retain
