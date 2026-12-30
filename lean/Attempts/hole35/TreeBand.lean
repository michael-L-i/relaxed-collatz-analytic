import Attempts.hole35.TreeTail
import Attempts.hole35.TreeError
/-! Uniform error bounds across one band of roots at all depths. -/

namespace RelaxedCollatz.Hole35Light.Sparse
open Finset
open scoped Classical
noncomputable section

theorem err_band (P : ℕ → Prop) {d : ℕ} (hd : 2 ≤ d) (M k : ℕ) :
    ∑ a ∈ Ico M (2*M), err P d a k ≤
    ∑ n ∈ Ico M (M*d^k), wt (defect P d) n := by
  induction k with
  | zero => simp [err]
  | succ k ih =>
    simp only [err, sum_range_succ, sum_add_distrib] at *
    rw [partition _ _ _ _ (by omega)]
    have hl : M ≤ M*d^k := Nat.le_mul_of_pos_right _ (by positivity)
    have hu : 2*M*d^k ≤ M*d^(k+1) := by
      rw [pow_succ,← mul_assoc]
      calc
        _ = M*d^k*2 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hd
    rw [← sum_Ico_consecutive _ hl (show M*d^k ≤ M*d^(k+1) by
      exact (Nat.mul_le_mul_right _ (by omega : M ≤ 2*M)).trans hu)]
    exact add_le_add ih (sum_le_sum_of_subset_of_nonneg
      (Ico_subset_Ico (le_refl _) hu) (fun n _ _ => wt_nonneg _ _))

theorem err_mono (P : ℕ → Prop) (d a : ℕ) {i j : ℕ} (h : i ≤ j) :
    err P d a i ≤ err P d a j :=
  sum_le_sum_of_subset_of_nonneg (range_mono h)
    (fun _ _ _ => sum_nonneg fun _ _ => wt_nonneg _ _)

theorem clean_parent {P : ℕ → Prop} {d : ℕ} (hd : 2 ≤ d) (ht : Thin (defect P d))
    {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℕ, ∀ M : ℕ, L ≤ M → 0 < M →
    ε * M ≤ (((Ico M (2*M)).filter P).card : ℝ) →
    ∃ a ∈ Ico M (2*M), P a ∧ ∀ k : ℕ,
      16 * ((Ico (a*d^k) ((a+1)*d^k)).filter (fun n => ¬ P n)).card < d^k := by
  obtain ⟨L,hL⟩ := thin_tail ht (show 0 < ε/32 by positivity)
  refine ⟨L,fun M hM hm hcard => ?_⟩
  let S := (Ico M (2*M)).filter P
  have ex : ∃ a ∈ S, ∀ k, err P d a k < 1/(32*M : ℝ) := by
    by_contra! neg
    choose! f hf using neg
    let K := S.sup f
    have upper := (err_band P hd M K).trans_lt
      (hL M _ hM (Nat.le_mul_of_pos_right _ (by positivity)))
    have low : (S.card:ℝ) * (1/(32*M : ℝ)) ≤ ∑ a ∈ Ico M (2*M), err P d a K := by
      rw [← nsmul_eq_mul,← sum_const]
      refine le_trans (sum_le_sum fun a ha =>
        (hf a ha).trans (err_mono P d a (show f a ≤ K from le_sup ha))) ?_
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun a _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => wt_nonneg _ _)
    have g := low.trans_lt upper
    rw [← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity)] at g
    change ε * M ≤ (S.card:ℝ) at hcard
    linarith
  obtain ⟨a,ha,h⟩ := ex
  obtain ⟨hi,hp⟩ := mem_filter.mp ha
  refine ⟨a,hi,hp,fun k => ?_⟩
  obtain ⟨lo,up⟩ := mem_Ico.mp hi
  have t := errors P hd (show 0 < a by omega) hp k
  have r : (a:ℝ)+1 ≤ 2*M := by exact_mod_cast up
  have u := (lt_div_iff₀ (by positivity)).mp (h k)
  have s : 16 * (((a:ℝ)+1) * err P d a k) < 1 := by
    have nn : 0 ≤ err P d a k := sum_nonneg fun _ _ => sum_nonneg fun _ _ => wt_nonneg _ _
    nlinarith [mul_le_mul_of_nonneg_right r nn]
  have v := mul_lt_mul_of_pos_left s (show 0 < (d:ℝ)^k by positivity)
  exact_mod_cast (show (16:ℝ) *
    (((Ico (a*d^k) ((a+1)*d^k)).filter (fun n => ¬ P n)).card : ℝ) < (d:ℝ)^k by
      linarith only [t,v])

end
end RelaxedCollatz.Hole35Light.Sparse
