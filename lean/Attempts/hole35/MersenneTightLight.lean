import Attempts.hole35.TowerPEFLight
import Attempts.hole35.EndpointHoleLight

/-!
# Track `hole35`, round 395 (ledger A919): the Mersenne-return line at `v*` is hole-avoidance at tight steps

Paper: notes §1837–§1840.  The trap classification (A912–A918) and the window exceptions (A914–A916) reduce to
`MR(a, v*(a))` for `a ≥ 10`.  With the excess `M` (`M + B_v + 2^a = 3^v`):

* `vstar_top_band` : minimality `3^(v−1) + 1 < 2^(a+1)` gives `M + 1 < 2^(a+1)` (top band).
* `mr_iff_not_hole` : in the top band, `MR a v ↔ ∃ c, InA c M` — **`MR(a, v*(a))` holds iff `M_a` is not a hole**.
* Non-tight steps follow from `mr_propagate`; at a **tight** step (`3^(v−1) + 1 < 2^a`, i.e. `v*(a−1) = v*(a)`):
  `tight_small_excess` (`M < 2^(a−1)`) and `tight_no_top_column` (`M < B_(v−1)`: the RB column `v − 1`, which is the
  propagation step, is unavailable, so a representation must start at column `≤ v − 3` by parity).
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem vstar_top_band {a v M : Nat} (he : M + Bq v + 2 ^ a = 3 ^ v) (hmin : 3 ^ (v - 1) + 1 < 2 ^ (a + 1))
    (hv : 1 ≤ v) : M + 1 < 2 ^ (a + 1) := by
  have h2 := two_Bq v
  have e3 : 3 ^ v = 3 * 3 ^ (v - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have e2 : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [Nat.pow_succ]; ring
  rw [e3] at he h2; rw [e2] at hmin ⊢
  generalize 3 ^ (v - 1) = P at he h2 hmin
  generalize 2 ^ a = Q at he hmin ⊢
  omega

theorem mr_iff_not_hole {a v M : Nat} (he : M + Bq v + 2 ^ a = 3 ^ v) (htop : M + 1 < 2 ^ (a + 1)) :
    MR a v ↔ ∃ c, InA c M := by
  rw [← MRb_one_iff]
  exact top_endpoint_iff (b := 1) (by norm_num) (by simpa using he) htop

theorem tight_small_excess {a v M : Nat} (he : M + Bq v + 2 ^ a = 3 ^ v) (htight : 3 ^ (v - 1) + 1 < 2 ^ a)
    (hv : 1 ≤ v) : 2 * M < 2 ^ a := by
  have h2 := two_Bq v
  have e3 : 3 ^ v = 3 * 3 ^ (v - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  rw [e3] at he h2
  generalize 3 ^ (v - 1) = P at he h2 htight
  generalize 2 ^ a = Q at he htight ⊢
  omega

theorem tight_no_top_column {a v M : Nat} (he : M + Bq v + 2 ^ a = 3 ^ v) (htight : 3 ^ (v - 1) + 1 < 2 ^ a)
    (hv : 1 ≤ v) : M < Bq (v - 1) := by
  have h2 := two_Bq v
  have h1 := two_Bq (v - 1)
  have e3 : 3 ^ v = 3 * 3 ^ (v - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  rw [e3] at he h2
  generalize 3 ^ (v - 1) = P at he h2 h1 htight
  generalize 2 ^ a = Q at he htight
  omega

/-- **Gap form** (round 396): the excess is half the gap between `3^v` and `2^(a+1)`, plus one half:
`2M + 2^(a+1) = 3^v + 1`. -/
theorem excess_gap_form {a v M : Nat} (he : M + Bq v + 2 ^ a = 3 ^ v) : 2 * M + 2 ^ (a + 1) = 3 ^ v + 1 := by
  have h2 := two_Bq v
  rw [Nat.pow_succ]
  generalize 2 ^ a = Q at he ⊢
  omega

/-- **Column-depth obstruction** (round 396): if `3^(v−k)(3^k − 1) + 2 < 2^(a+1)` then `M < B_(v−k)`, so the RB column
`v − k` is unavailable for the excess `M`.  By Weyl equidistribution of `(a+1) log₃ 2`, depth `≥ 2m + 1` is forced for a
set of `a` of density `η_m = −log₃(1 − 3^(1−2m)) > 0`, for every `m`. -/
theorem no_column {a v k M : Nat} (hk : k ≤ v) (he : M + Bq v + 2 ^ a = 3 ^ v)
    (h : 3 ^ (v - k) * (3 ^ k - 1) + 2 < 2 ^ (a + 1)) : M < Bq (v - k) := by
  have h2 := two_Bq v
  have h1 := two_Bq (v - k)
  have e3 : 3 ^ v = 3 ^ (v - k) * 3 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  have hK : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
  have ep : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [Nat.pow_succ]; ring
  rw [e3] at h2 he; rw [ep] at h
  have hm : 3 ^ (v - k) * (3 ^ k - 1) + 3 ^ (v - k) = 3 ^ (v - k) * 3 ^ k := by
    have : 3 ^ k - 1 + 1 = 3 ^ k := by omega
    calc 3 ^ (v - k) * (3 ^ k - 1) + 3 ^ (v - k) = 3 ^ (v - k) * (3 ^ k - 1 + 1) := by ring
      _ = 3 ^ (v - k) * 3 ^ k := by rw [this]
  generalize 3 ^ (v - k) * 3 ^ k = R at h2 he hm
  generalize 3 ^ (v - k) * (3 ^ k - 1) = S at h hm
  generalize 3 ^ (v - k) = P at h1 hm
  generalize 2 ^ a = Q at he h
  omega

#print axioms excess_gap_form
#print axioms no_column

/-- Control: `a = 10`, `v* = 7` (tight: `3^6 + 1 = 730 < 1024`): `M = 1094 − 1024 = 70`; `MR 10 7 ↔ 70` not a hole. -/
example : MR 10 7 ↔ ∃ c, InA c 70 :=
  mr_iff_not_hole (by decide) (by norm_num)

#print axioms vstar_top_band
#print axioms mr_iff_not_hole
#print axioms tight_small_excess
#print axioms tight_no_top_column

end RelaxedCollatz.Hole35Light
