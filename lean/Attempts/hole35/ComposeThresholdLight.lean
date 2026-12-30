import Attempts.hole35.HighRegionLight

/-!
# Track `hole35`, round 445 (ledger A969): composition lowers the high-region threshold — SHARP-HIT needs infinitely many
# independent staircases

Paper: notes §2013–§2016.  Write `D(j,k) = 3^k − 2^j` and the high-region threshold `T(j,k) = 2^j / D(j,k)`
(A968: every staircase at `(j,k)` lives in `y ≥ T(j,k)`).  Composing staircases (A932 `stair_compose`) adds the pairs:

* `compose_D` : `D(j₁+j₂, k₁+k₂) = 3^(k₁)·D(j₂,k₂) + 2^(j₂)·D(j₁,k₁)`.
* `compose_threshold_left`, `compose_threshold_right` : `T(j₁+j₂, k₁+k₂) < T(j₁,k₁)` and `< T(j₂,k₂)`
  (stated without division: `2^(j₁+j₂)·D₁ < 2^(j₁)·D` and `2^(j₁+j₂)·D₂ < 2^(j₂)·D`).
So every composite of a finite set of staircases has threshold below the largest generator threshold, while the best
lower approximants of log₂3 have unbounded thresholds: **no finite generating set of staircases reaches all best
approximants** — each SHARP-HIT base needs an independent high-region staircase (exact obstruction).
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem compose_D {j1 k1 j2 k2 : Nat} (h1 : 2 ^ j1 ≤ 3 ^ k1) (h2 : 2 ^ j2 ≤ 3 ^ k2) :
    3 ^ (k1 + k2) - 2 ^ (j1 + j2) = 3 ^ k1 * (3 ^ k2 - 2 ^ j2) + 2 ^ j2 * (3 ^ k1 - 2 ^ j1) := by
  rw [Nat.pow_add, Nat.pow_add, Nat.mul_sub, Nat.mul_sub]
  have a1 : 3 ^ k1 * 2 ^ j2 ≤ 3 ^ k1 * 3 ^ k2 := Nat.mul_le_mul_left _ h2
  have a2 : 2 ^ j2 * 2 ^ j1 ≤ 2 ^ j2 * 3 ^ k1 := Nat.mul_le_mul_left _ h1
  have a3 : 2 ^ j1 * 2 ^ j2 = 2 ^ j2 * 2 ^ j1 := by ring
  have a4 : 3 ^ k1 * 2 ^ j2 = 2 ^ j2 * 3 ^ k1 := by ring
  omega

theorem compose_threshold_left {j1 k1 j2 k2 : Nat} (h1 : 2 ^ j1 < 3 ^ k1) (h2 : 2 ^ j2 < 3 ^ k2) :
    2 ^ (j1 + j2) * (3 ^ k1 - 2 ^ j1) < 2 ^ j1 * (3 ^ (k1 + k2) - 2 ^ (j1 + j2)) := by
  rw [compose_D h1.le h2.le, Nat.pow_add]
  have hD2 : 0 < 3 ^ k2 - 2 ^ j2 := by omega
  have hp : 0 < 2 ^ j1 * 3 ^ k1 := Nat.mul_pos (Nat.two_pow_pos _) (pow_pos (by norm_num) _)
  have : 0 < 2 ^ j1 * (3 ^ k1 * (3 ^ k2 - 2 ^ j2)) := by
    rw [← mul_assoc]; exact Nat.mul_pos hp hD2
  nlinarith [this]

theorem compose_threshold_right {j1 k1 j2 k2 : Nat} (h1 : 2 ^ j1 < 3 ^ k1) (h2 : 2 ^ j2 < 3 ^ k2) :
    2 ^ (j1 + j2) * (3 ^ k2 - 2 ^ j2) < 2 ^ j2 * (3 ^ (k1 + k2) - 2 ^ (j1 + j2)) := by
  rw [compose_D h1.le h2.le, Nat.pow_add]
  have hD1 : 0 < 3 ^ k1 - 2 ^ j1 := by omega
  have hD2 : 0 < 3 ^ k2 - 2 ^ j2 := by omega
  -- 2^j1·2^j2·D2 < 2^j2·(3^k1·D2 + 2^j2·D1) since 2^j1 < 3^k1
  have hlt : 2 ^ j1 * (3 ^ k2 - 2 ^ j2) < 3 ^ k1 * (3 ^ k2 - 2 ^ j2) := Nat.mul_lt_mul_of_pos_right h1 hD2
  have hp2 : 0 < 2 ^ j2 := Nat.two_pow_pos _
  have h3 : 2 ^ j2 * (2 ^ j1 * (3 ^ k2 - 2 ^ j2)) < 2 ^ j2 * (3 ^ k1 * (3 ^ k2 - 2 ^ j2)) :=
    Nat.mul_lt_mul_of_pos_left hlt hp2
  have h4 : 0 ≤ 2 ^ j2 * (2 ^ j2 * (3 ^ k1 - 2 ^ j1)) := Nat.zero_le _
  nlinarith [h3, h4]

#print axioms compose_D
#print axioms compose_threshold_left
#print axioms compose_threshold_right

end RelaxedCollatz.Hole35Light
