import Attempts.hole35.SparseSwitch
import Attempts.hole35.ReverseCount

/-! Uniform logarithmic mass from distinct ordinary inverse depths. -/
namespace RelaxedCollatz.Hole35Light.Sparse
open Finset

theorem depth_sum {b K : ℕ} {δ : ℝ} (hd : 0 < δ) (T : ℕ → Finset ℕ)
    (dis : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (sub : ∀ i, ∀ z ∈ T i, 0 < z ∧ z ≤ 2^(10*(K+i))*b ∧ Anc b z)
    (low : ∀ i, (b:ℝ)⁻¹ * δ ≤ ∑ z ∈ T i, (z:ℝ)⁻¹) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    (b:ℝ)⁻¹ * (δ / (2 * Real.log (2^20 : ℝ)) * Real.log X) ≤ reciprocalMass (Anc b) X := by
  classical
  let R := (2:ℕ)^20
  have hr : 1 < R := by decide
  have hr' : 0 < Real.log (2^20 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨R^(K+b+1),fun X hx => ?_⟩
  let n := Nat.log R X
  have hn : K+b+1 ≤ n := Nat.le_log_of_pow_le hr hx
  have hX : R ≤ X := (Nat.le_self_pow (by omega : K+b+1 ≠ 0) R).trans hx
  have fit : ∀ z ∈ (range n).biUnion T, z ∈ Icc 1 X ∧ Anc b z := by
    intro z hz
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hz
    obtain ⟨pos,le,h⟩ := sub i z ht
    refine ⟨mem_Icc.mpr ⟨pos, le.trans ?_⟩,h⟩
    have hi' := mem_range.mp hi
    calc
      _ ≤ 2^(10*(K+i))*2^b := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ ≤ R^n := by
        unfold R
        rw [← pow_add,← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ X := Nat.pow_log_le_self _ (by omega)
  have logle := ReverseWord.logScale hr hX
  change Real.log X ≤ (n:ℝ) * (2 * Real.log (R:ℝ)) at logle
  have e : (R:ℝ) = 2^20 := by unfold R; norm_cast
  rw [e] at logle
  calc
    _ ≤ (b:ℝ)⁻¹ * (δ / (2 * Real.log (2^20 : ℝ)) * (n * (2 * Real.log (2^20 : ℝ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left logle (by positivity)) (by positivity)
    _ = ∑ _i ∈ range n, (b:ℝ)⁻¹ * δ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      field_simp
    _ ≤ ∑ i ∈ range n, ∑ z ∈ T i, (z:ℝ)⁻¹ := sum_le_sum fun i _ => low i
    _ = ∑ z ∈ (range n).biUnion T, (z:ℝ)⁻¹ :=
      (sum_biUnion (fun i _ j _ h => dis i j h)).symm
    _ ≤ reciprocalMass (Anc b) X := by
      unfold reciprocalMass
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (show (range n).biUnion T ⊆ Icc 1 X from fun z hz => (fit z hz).1)
        (fun z _ _ => by split <;> positivity))
      apply sum_le_sum
      intro z hz
      simp [(fit z hz).2]

#print axioms depth_sum
end RelaxedCollatz.Hole35Light.Sparse
