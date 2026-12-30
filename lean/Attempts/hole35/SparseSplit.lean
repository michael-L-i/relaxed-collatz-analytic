import Attempts.hole35.SparseBalance

/-! The one-sided binary and ternary harmonic splitting bounds. -/
namespace RelaxedCollatz.Hole35Light.Sparse
open Finset
noncomputable section
open scoped Classical

theorem mass_step (G : ℕ → Prop) (X : ℕ) :
    mass G (X+1) = mass G X + wt G X := sum_range_succ ..

theorem wt_le (G : ℕ → Prop) (n : ℕ) : wt G n ≤ (n:ℝ)⁻¹ := by
  unfold wt; split <;> simp

theorem binary_split (G : ℕ → Prop) (X : ℕ) :
    mass (fun n => G (2*n)) X + mass (fun n => G (2*n+1)) X + (X:ℝ)⁻¹ ≤
    2*mass G (2*X)+1 := by
  induction X with
  | zero => simp [mass]
  | succ X ih =>
    rw [Nat.mul_succ, mass_step, mass_step, mass_step G, mass_step G]
    by_cases hx : X = 0
    · subst X
      norm_num [mass,wt]
      split_ifs <;> norm_num
    have he : wt (fun n => G (2*n)) X = 2*wt G (2*X) := by
      by_cases h : G (2*X) <;> simp [wt,h] ; ring
    have ho : wt (fun n => G (2*n+1)) X + ((X+1:ℕ):ℝ)⁻¹ ≤
        2*wt G (2*X+1) + (X:ℝ)⁻¹ := by
      by_cases h : G (2*X+1)
      · simp only [wt,ite_eq_left h,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
        have q : 1 / ((X:ℝ)+1) ≤ 2/(2*X+1:ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        rw [one_div,div_eq_mul_inv] at q
        linarith
      · simp only [wt,ite_eq_right h,mul_zero,zero_add]
        gcongr
        omega
    linarith

theorem binary_tail (G : ℕ → Prop) (X : ℕ) :
    mass G (2*X) ≤ mass G X + 1 := by
  by_cases hx : X = 0
  · simp [hx]
  unfold mass
  rw [two_mul, sum_range_add]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ _i ∈ range X, (X:ℝ)⁻¹ := by
      apply sum_le_sum
      intro i _
      apply (wt_le G (X+i)).trans
      gcongr
      omega
    _ = 1 := by simp [mul_inv_cancel₀ (show (X:ℝ) ≠ 0 by positivity)]

theorem triple_bound (G : ℕ → Prop) (n j : ℕ) (hn : 0 < n) :
    3*wt G (3*n+j) ≤ wt (fun k => G (3*k+j)) n := by
  by_cases h : G (3*n+j)
  · simp only [wt, ite_eq_left h,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  · simp [wt,h]

theorem ternary_split (G : ℕ → Prop) (X : ℕ) :
    3*mass G (3*X) ≤ mass (fun n => G (3*n)) X + mass (fun n => G (3*n+1)) X +
    mass (fun n => G (3*n+2)) X + 6 := by
  induction X with
  | zero => simp [mass]
  | succ X ih =>
    rw [Nat.mul_succ, mass_step G, mass_step G, mass_step G, mass_step, mass_step, mass_step]
    by_cases hx : X = 0
    · subst X
      norm_num [mass,wt] at *
      split_ifs <;> norm_num
    · have t := triple_bound G X 0 (by omega)
      simp only [add_zero] at t
      linarith [triple_bound G X 1 (by omega), triple_bound G X 2 (by omega)]

theorem split_input (G : ℕ → Prop) : splitInput G := by
  refine ⟨6, fun X => ⟨?_,?_⟩⟩
  · linarith [binary_split G X,binary_tail G X,show 0 ≤ (X:ℝ)⁻¹ by positivity]
  · have h : mass G X ≤ mass G (3*X) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => wt_nonneg _ _
    linarith [ternary_split G X]

theorem core_to_triple (hl : OrdinaryLower) {m : ℕ} (hm : m % 3 ≠ 0) :
    Thin (fun n => Good m n ∧ ¬ Fwd (3*n+1) m) :=
  balanced_good hl hm (split_input _)

#print axioms core_to_triple
end
end RelaxedCollatz.Hole35Light.Sparse
