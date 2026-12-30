import Attempts.hole35.SparseSwitch

/-! Uniform exponential tail for finite sets of ordinary inverse words.
We allow zero letters in the tilted majorant.  For each fixed suffix
the tilted weight of all possible heads is bounded by 4. -/

namespace RelaxedCollatz.Hole35Light.Sparse
open Finset Filter

private theorem head_sum (s : Finset ℕ) :
    ∑ i ∈ s, ((3:ℝ)/4)^i ≤ 4 := by
  obtain ⟨N,hN⟩ := exists_nat_subset_range s
  apply (sum_le_sum_of_subset_of_nonneg hN (fun _ _ _ => by positivity)).trans
  have h := geom_sum_mul ((3:ℝ)/4) N
  linarith [show 0 ≤ ((3:ℝ)/4)^N by positivity]

theorem tilted_sum (k : ℕ) (S : Finset (List ℕ))
    (h : ∀ w ∈ S, w.length = k) :
    ∑ w ∈ S, ((3:ℝ)/4)^w.sum ≤ 4^k := by
  induction k generalizing S with
  | zero =>
    have sub : S ⊆ {[]} := fun w hw =>
      mem_singleton.mpr (List.length_eq_zero_iff.mp (h w hw))
    apply (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
    simp
  | succ k ih =>
    let T := S.image List.tail
    have ht : ∀ v ∈ T, v.length = k := by
      intro v hv
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
      rw [List.length_tail, h w hw, Nat.add_sub_cancel]
    have sub : ∀ w ∈ S, w.tail ∈ T := fun w hw => mem_image_of_mem _ hw
    rw [← sum_fiberwise_of_maps_to sub, pow_succ']
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih T ht) (by norm_num : (0:ℝ) ≤ 4))
    rw [mul_sum]
    apply sum_le_sum
    intro v _
    let U := S.filter (fun w => w.tail = v)
    let H := fun w : List ℕ => w.headD 0
    have split (w : List ℕ) (hw : w ∈ U) : w = H w :: v := by
      obtain ⟨hs,he⟩ := mem_filter.mp hw
      cases w with
      | nil => have eq := h [] hs; simp at eq
      | cons i w => simp [H, ← he]
    have inj : Set.InjOn H ↑U := by
      intro w hw z hz eq
      exact (split w hw).trans ((congrArg (fun i => i :: v) eq).trans (split z hz).symm)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (head_sum (U.image H))
      (by positivity : 0 ≤ ((3:ℝ)/4)^v.sum))
    rw [sum_image inj, sum_mul]
    apply sum_le_sum
    intro w hw
    have hs := congrArg List.sum (split w hw)
    rw [hs,List.sum_cons,pow_add]

theorem exponential_tail {k : ℕ} {S : Finset (List ℕ)}
    (h : ∀ w ∈ S, w.length = k ∧ 10 * k < w.sum) :
    ∑ w ∈ S, (3:ℝ)^k / 2^w.sum ≤ (12 / ((3:ℝ)/2)^10)^k := by
  calc
    _ ≤ ∑ w ∈ S, ((3:ℝ)^k / ((3:ℝ)/2)^(10 * k)) * ((3:ℝ)/4)^w.sum := by
      apply sum_le_sum
      intro w hw
      have hp := pow_le_pow_right₀ (by norm_num : 1 ≤ (3:ℝ)/2) (h w hw).2.le
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      refine (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (3:ℝ)^k/2^w.sum)).trans_eq ?_
      rw [div_mul_eq_mul_div,mul_div_assoc,← div_pow]
      norm_num
    _ ≤ (3:ℝ)^k / ((3:ℝ)/2)^(10 * k) * 4^k := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (tilted_sum k S fun w hw => (h w hw).1) (by positivity)
    _ = _ := by rw [pow_mul,div_mul_eq_mul_div,← mul_pow,← div_pow]; norm_num

theorem tail_bound {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ S : Finset (List ℕ),
      (∀ w ∈ S, w.length = k ∧ (∀ i ∈ w, 0 < i) ∧ 10 * k < w.sum) →
      ∑ w ∈ S, (3:ℝ)^k / 2^w.sum < ε := by
  have decay := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ 12 / ((3:ℝ)/2)^10) (by norm_num)
  obtain ⟨K,hK⟩ := eventually_atTop.mp (decay.eventually (gt_mem_nhds he))
  exact ⟨K,fun k hk S h => (exponential_tail (S := S) (k := k)
    (fun w hw => ⟨(h w hw).1,(h w hw).2.2⟩)).trans_lt (hK k hk)⟩

/-- Passing from a uniform density floor to a linear exponent budget
costs at most half the floor, independently of the residue. -/
theorem truncated_weight {δ : ℝ} (hd : 0 < δ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ S : Finset (List ℕ),
      (∀ w ∈ S, w.length = k ∧ ∀ i ∈ w, 0 < i) →
      δ ≤ ∑ w ∈ S, (3:ℝ)^k / 2^w.sum →
      δ/2 ≤ ∑ w ∈ S with w.sum ≤ 10 * k, (3:ℝ)^k / 2^w.sum := by
  obtain ⟨K,hK⟩ := tail_bound (half_pos hd)
  refine ⟨K,fun k hk S h hlo => ?_⟩
  have hh := hK k hk (S.filter (fun w => ¬ w.sum ≤ 10 * k)) (by
    intro w hw
    obtain ⟨hs,hn⟩ := mem_filter.mp hw
    exact ⟨(h w hs).1,(h w hs).2,lt_of_not_ge hn⟩)
  rw [← sum_filter_add_sum_filter_not S (fun w => w.sum ≤ 10 * k)] at hlo
  linarith

#print axioms tail_bound
#print axioms truncated_weight
end RelaxedCollatz.Hole35Light.Sparse
