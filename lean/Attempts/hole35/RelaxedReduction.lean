import Attempts.hole35.NaturalDensity
import Attempts.hole35.ReverseAbundance
import Attempts.hole35.SelectedAverage

/-! C-R71 and C-R72. Conditional reduction only. Neither analytic input
is asserted here. Selected.wordBound_of_tables suffices for the second. -/

namespace RelaxedCollatz.Hole35Light
open Sparse ReverseWord

theorem sparse_of_ordinary (hl : OrdinaryLower) {m : ℕ} (hm : m % 3 ≠ 0) :
    SparseFailures m := by
  by_contra h
  exact conflict (fun n => Fwd n m) (two_defects hl hm) (three_defects hl hm)
    (large_fwd hl hm) (bands_failure h)

theorem relaxed_path_of_estimates (hl : OrdinaryLower) (hw : WordBound)
    (x m : ℕ) (hm : m % 3 ≠ 0) : Fwd x m :=
  reach_of_density_estimates hm (sparse_of_ordinary hl hm) (abundant_of_words hw x)

theorem relaxed_coverage_of_estimates (hl : OrdinaryLower) (hw : WordBound) :
    RelaxedCoverage :=
  coverage_of_words (sparse_of_ordinary hl (by decide)) hw

theorem relaxed_coverage_of_blocks (hl : OrdinaryLower) (b : Selected.BlockData) :
    RelaxedCoverage :=
  relaxed_coverage_of_estimates hl (Selected.wordBound b)

#print axioms sparse_of_ordinary
#print axioms relaxed_path_of_estimates
#print axioms relaxed_coverage_of_estimates
#print axioms relaxed_coverage_of_blocks
end RelaxedCollatz.Hole35Light
