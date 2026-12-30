import Attempts.hole35.RootLadderLight

/-!
# Track `hole35`, round 401 (ledger A925): the ceiling of size-controlled ladders on root windows

Paper: notes §1861–§1864.  In a root window (`t = (H − B_k)/2 ≥ B_(k+1)`) the ladder quotients satisfy
`2^(m−1) x_m = t − Σ_{i<m} 2^(i−1) B_(k−i)`; rung `m` uses `rows_auto`, which needs `x_m < B_(k−m+3)`.

* `rung5_size_fails` : `16·B_(k−2) + B_(k−1) + 2B_(k−2) + 4B_(k−3) + 8B_(k−4) ≤ B_(k+1)` (`k ≥ 4`), so for every
  root-window `t` the rung-5 quotient is `≥ B_(k−2)`: **rung 5 (and beyond) is never size-admissible**.
* `rung4_threshold` : `9B_(k−1) + 2B_(k−2) + 4B_(k−3) = (91·3^(k−3) − 15)/2` (`k ≥ 3`): rung 4 is size-admissible iff
  `t < (91·3^(k−3) − 15)/2 ≈ 1.685·3^k`.
Hence size-controlled ladders decide at most `1/2 + 1/4 + (1/8)·(91/27 − 3)/1 ≈ 79.63%` of a root window; the rest needs
row-count control beyond size (few rows, large digits).
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem rung5_size_fails {k : Nat} (hk : 4 ≤ k) :
    16 * Bq (k - 2) + Bq (k - 1) + 2 * Bq (k - 2) + 4 * Bq (k - 3) + 8 * Bq (k - 4) ≤ Bq (k + 1) := by
  have b0 := two_Bq (k - 4)
  have b1 := two_Bq (k - 3)
  have b2 := two_Bq (k - 2)
  have b3 := two_Bq (k - 1)
  have b5 := two_Bq (k + 1)
  have e1 : 3 ^ (k - 3) = 3 * 3 ^ (k - 4) := by rw [← Nat.pow_succ']; congr 1; omega
  have e2 : 3 ^ (k - 2) = 9 * 3 ^ (k - 4) := by
    rw [show k - 2 = (k - 4) + 2 by omega, Nat.pow_add]; ring
  have e3 : 3 ^ (k - 1) = 27 * 3 ^ (k - 4) := by
    rw [show k - 1 = (k - 4) + 3 by omega, Nat.pow_add]; ring
  have e5 : 3 ^ (k + 1) = 243 * 3 ^ (k - 4) := by
    rw [show k + 1 = (k - 4) + 5 by omega, Nat.pow_add]; ring
  rw [e1] at b1; rw [e2] at b2; rw [e3] at b3; rw [e5] at b5
  generalize 3 ^ (k - 4) = P at b0 b1 b2 b3 b5
  omega

theorem rung4_threshold {k : Nat} (hk : 3 ≤ k) :
    2 * (9 * Bq (k - 1) + 2 * Bq (k - 2) + 4 * Bq (k - 3)) + 15 = 91 * 3 ^ (k - 3) := by
  have b1 := two_Bq (k - 3)
  have b2 := two_Bq (k - 2)
  have b3 := two_Bq (k - 1)
  have e2 : 3 ^ (k - 2) = 3 * 3 ^ (k - 3) := by rw [← Nat.pow_succ']; congr 1; omega
  have e3 : 3 ^ (k - 1) = 9 * 3 ^ (k - 3) := by
    rw [show k - 1 = (k - 3) + 2 by omega, Nat.pow_add]; ring
  rw [e2] at b2; rw [e3] at b3
  generalize 3 ^ (k - 3) = P at b1 b2 b3 ⊢
  omega

#print axioms rung5_size_fails
#print axioms rung4_threshold

end RelaxedCollatz.Hole35Light
