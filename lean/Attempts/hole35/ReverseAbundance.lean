import Attempts.hole35.ReverseCount

namespace RelaxedCollatz.Hole35Light.ReverseWord
open Finset
noncomputable section

theorem abundant_of_words (H : WordBound) (x : ℕ) : AbundantAncestors x := by
  classical
  obtain ⟨Q,y,hq,H⟩ := H
  obtain ⟨a,hx,hp,ha,he⟩ := steer_nonperiodic x y Q hq
  obtain ⟨B,C,δ,hd,H⟩ := H a ha he
  choose S hs hl using fun i : ℕ => H (Q+2*i) (by omega)
  let T := fun i => (S i).image (endpoint a)
  let K := 3^(C*(Q+2)) * (a+B) + 2
  have hk : 1 < K := by unfold K; omega
  have hk' : 0 < Real.log K := Real.log_pos (by exact_mod_cast hk)
  let c : ℝ := δ / (a+B : ℝ)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c / (2 * Real.log K),by positivity,K,?_⟩
  intro X hX
  let n := Nat.log K X
  have dis : (↑(range n) : Set ℕ).PairwiseDisjoint T := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro z hi hj
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    obtain ⟨w,hw,e⟩ := mem_image.mp hj
    have A := hs i v hv
    have D := hs j w hw
    have p := at_most_two_levels hp (fit A) (show Fits a w (endpoint a v) by
      rw [← e]; exact fit D) ⟨A.1,A.2.1⟩ ⟨D.1,D.2.1⟩
    omega
  have sub : ∀ z ∈ (range n).biUnion T, z ∈ Icc 1 X ∧ ReverseAncestor x z := by
    intro z hz
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
    have A := hs i w hw
    obtain ⟨hz',hb⟩ := size A ha
    refine ⟨mem_Icc.mpr ⟨hz',?_⟩,chain hx ⟨_,iter (fit A)⟩⟩
    have hi' := mem_range.mp hi
    have hn : 1 ≤ n := by omega
    have len : w.length ≤ C*(Q+2)*n := by
      rw [mul_assoc]
      refine A.2.2.1.trans (Nat.mul_le_mul_left _ ?_)
      nlinarith
    calc
      _ ≤ 2^(Q+2*i) * endpoint a w := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ _ := hb
      _ ≤ (3^(C*(Q+2)))^n * (a+B)^n := by
        rw [← pow_mul]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) len)
          (Nat.le_self_pow (by omega) _)
      _ ≤ K^n := by rw [← mul_pow]; exact Nat.pow_le_pow_left (by unfold K; omega) _
      _ ≤ X := Nat.pow_log_le_self _ (by omega)
  calc
    _ ≤ c / (2 * Real.log K) * (n * (2 * Real.log K)) :=
      mul_le_mul_of_nonneg_left (logScale hk hX) (by positivity)
    _ = ∑ _i ∈ range n, c := by
      rw [sum_const, card_range, nsmul_eq_mul]
      field_simp
    _ ≤ ∑ i ∈ range n, ∑ z ∈ T i, (z : ℝ)⁻¹ :=
      sum_le_sum fun i _ => layer ha hp (hs i) (hl i)
    _ = ∑ z ∈ (range n).biUnion T, (z : ℝ)⁻¹ := (sum_biUnion dis).symm
    _ ≤ reciprocalMass (ReverseAncestor x) X := by
      unfold reciprocalMass
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (show (range n).biUnion T ⊆ Icc 1 X from fun z hz => (sub z hz).1)
        (fun z _ _ => by split <;> positivity))
      apply sum_le_sum
      intro z hz
      simp [(sub z hz).2]

theorem coverage_of_words (s : SparseFailures 1) (h : WordBound) : RelaxedCoverage :=
  coverage_of_density_estimates s fun x _ => abundant_of_words h x

#print axioms abundant_of_words
#print axioms coverage_of_words
end
end RelaxedCollatz.Hole35Light.ReverseWord
