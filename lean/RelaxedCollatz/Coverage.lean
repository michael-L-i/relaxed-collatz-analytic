import Attempts.hole35.RelaxedReduction
import Attempts.hole35.RetainProof
import Attempts.hole35.CoinBridge
import Attempts.hole35.CoinRetainProof

/-! Unconditional coverage for the relaxed moves in RelaxedCollatz.Basic. -/
namespace RelaxedCollatz
open Hole35Light

theorem ordinaryPredecessorLower : Sparse.OrdinaryLower :=
  Sparse.Coin.ordinary Sparse.Coin.lower

theorem relaxedCoverage : RelaxedCoverage :=
  relaxed_coverage_of_estimates ordinaryPredecessorLower ReverseWord.Selected.Retain.word_bound

theorem reachEveryPositive (n : ℕ) (hn : 0 < n) : Reach n :=
  relaxedCoverage n hn

theorem relaxedPath (x m : ℕ) (hm : m % 3 ≠ 0) : Fwd x m :=
  relaxed_path_of_estimates ordinaryPredecessorLower ReverseWord.Selected.Retain.word_bound x m hm

#print axioms ordinaryPredecessorLower
#print axioms relaxedCoverage
#print axioms reachEveryPositive
#print axioms relaxedPath
end RelaxedCollatz
