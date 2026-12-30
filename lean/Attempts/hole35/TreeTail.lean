import Attempts.hole35.SparseBalance

/-! Uniform tail control for any set of finite reciprocal mass. -/
namespace RelaxedCollatz.Hole35Light.Sparse
open Finset Filter
open scoped Classical
noncomputable section

theorem thin_tail {D : ℕ → Prop} (h : Thin D) {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℕ, ∀ M X : ℕ, L ≤ M → M ≤ X →
      ∑ n ∈ Ico M X, wt D n < ε := by
  obtain ⟨C,hC⟩ := thin_iff.mp h
  have hs : Summable (wt D) := summable_of_sum_le (fun n => wt_nonneg D n) (by
    intro s
    obtain ⟨x,hx⟩ := exists_nat_subset_range s
    exact (sum_le_sum_of_subset_of_nonneg hx (fun n _ _ => wt_nonneg _ _)).trans (hC x))
  obtain ⟨L,hL⟩ := (eventually_atTop.1 (hs.hasSum.tendsto_sum_nat.eventually
    (lt_mem_nhds (show (∑' n, wt D n) - ε < ∑' n, wt D n by linarith))))
  refine ⟨L,fun M X hM hX => ?_⟩
  have g := hs.sum_le_tsum (range X) (fun n _ => wt_nonneg _ _)
  have b := hL M hM
  change (∑' n, wt D n) - ε < ∑ n ∈ range M, wt D n at b
  linarith [sum_range_add_sum_Ico (wt D) hX]

end
end RelaxedCollatz.Hole35Light.Sparse
