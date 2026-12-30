import Attempts.hole35.OrdinaryDecode

/-! Finite geometric mass of ordinary extensions. Stored words put
the latest inverse operation at the front. -/
namespace RelaxedCollatz.Hole35Light.Sparse
open Finset

private theorem head_weight (s : Finset ℕ) (hs : ∀ i ∈ s, 0 < i) :
    ∑ i ∈ s, (1:ℝ)/2^i ≤ 1 := by
  obtain ⟨N,hN⟩ := exists_nat_subset_range s
  have sub : s ⊆ Ico 1 (N+1) := fun i hi =>
    mem_Ico.mpr ⟨hs i hi,(mem_range.mp (hN hi)).trans (Nat.lt_succ_self _)⟩
  apply (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
  have g := geom_sum_mul ((1:ℝ)/2) (N+1)
  rw [← sum_range_add_sum_Ico _ (by omega : 1 ≤ N+1)] at g
  simp only [sum_range_one,pow_zero,div_pow,one_pow] at g
  linarith [show 0 ≤ (1:ℝ)/2^(N+1) by positivity]

theorem extensions_weight (w : OWord) (k : ℕ) (S : Finset OWord)
    (h : ∀ v ∈ S, v.length = k ∧ Valid v ∧ ∃ u, v = u ++ w) :
    ∑ v ∈ S, (1:ℝ)/2^v.sum ≤ 1/2^w.sum := by
  induction k using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    by_cases hk : k ≤ w.length
    · have sub : S ⊆ {w} := by
        intro v hv
        obtain ⟨he,_,u,rfl⟩ := h v hv
        rw [List.length_append] at he
        have hu : u = [] := List.length_eq_zero_iff.mp (by omega)
        simp [hu]
      apply (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
      simp
    let T := S.image List.tail
    have ht : ∀ v ∈ T, v.length = k-1 ∧ Valid v ∧ ∃ u, v = u ++ w := by
      intro v hv
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
      obtain ⟨he,hp,u,rfl⟩ := h z hz
      cases u with
      | nil => simp at he; omega
      | cons i u =>
        rw [List.cons_append] at *
        exact ⟨by rw [List.length_tail,he], hp.cons.2, u, rfl⟩
    have sub : ∀ v ∈ S, v.tail ∈ T := fun v hv => mem_image_of_mem _ hv
    rw [← sum_fiberwise_of_maps_to sub]
    refine le_trans ?_ (ih (k-1) (by omega) T ht)
    apply sum_le_sum
    intro v _
    let U := S.filter (fun z => z.tail = v)
    let H := fun z : OWord => z.headD 0
    have split (z : OWord) (hz : z ∈ U) : z = H z :: v := by
      obtain ⟨hs,he⟩ := mem_filter.mp hz
      cases z with
      | nil => have eq := (h [] hs).1; simp at eq; omega
      | cons i z => simp [H, ← he]
    have inj : Set.InjOn H ↑U := by
      intro z hz y hy eq
      exact (split z hz).trans ((congrArg (fun i => i :: v) eq).trans (split y hy).symm)
    have pos : ∀ i ∈ U.image H, 0 < i := by
      intro i hi
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
      have g := (h z (mem_filter.mp hz).1).2.1
      exact (show Valid (H z :: v) by rwa [← split z hz]).cons.1
    have up := mul_le_mul_of_nonneg_right (head_weight _ pos)
      (by positivity : 0 ≤ (1:ℝ)/2^v.sum)
    rw [one_mul,sum_image inj,sum_mul] at up
    refine le_trans ?_ up
    apply sum_le_sum
    intro z hz
    have hs := congrArg List.sum (split z hz)
    rw [hs,List.sum_cons,pow_add,div_mul_div_comm,one_mul]

#print axioms extensions_weight
end RelaxedCollatz.Hole35Light.Sparse
