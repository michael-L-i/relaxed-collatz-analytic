import Attempts.hole35.Cert21GapLight
import Attempts.hole35.ColumnLight

/-!
# Track `hole35`, round 398 (ledger A922): half-gaps are closed under RB columns; hole half-gaps descend

Paper: notes §1849–§1852.  Both open ends (SHARP-HIT, A919–A920; CERT21, A921) ask that half-gaps between powers of 2
and scaled powers of 3 avoid the hole set.  Generalized half-gap: `H(c; x, y) = (c·3^y + 1 − 2^x)/2` (`c` odd), i.e.
`2H + 2^x = c·3^y + 1`.

* `halfgap_column` : if `2H + 2^x = c·3^y + 1`, `H = 2t + B_k` (`k ≤ y`) and `2c' + 1 = c·3^(y−k)`, then
  `2t + 2^(x−1) = c'·3^k + 1` — an RB column step maps `H(c; x, y)` to the half-gap `H(c'; x−1, k)`.
* `halfgap_descent` : a hole half-gap with a column `k` satisfying `T_descent`'s size condition forces a hole half-gap
  one level down.  So every hole half-gap descends through the half-gap family to a root hole (no admissible column).
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem halfgap_column {c c' x y k H t : Nat} (hx : 1 ≤ x) (hk : k ≤ y) (hH : 2 * H + 2 ^ x = c * 3 ^ y + 1)
    (ht : H = 2 * t + Bq k) (hc : 2 * c' + 1 = c * 3 ^ (y - k)) : 2 * t + 2 ^ (x - 1) = c' * 3 ^ k + 1 := by
  have hB := two_Bq k
  have e3 : c * 3 ^ y = (2 * c' + 1) * 3 ^ k := by rw [hc, mul_assoc, ← Nat.pow_add]; congr 2; omega
  have e2 : 2 ^ x = 2 * 2 ^ (x - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  rw [e3, e2, ht] at hH
  have e4 : (2 * c' + 1) * 3 ^ k = 2 * (c' * 3 ^ k) + 3 ^ k := by ring
  rw [e4] at hH
  generalize c' * 3 ^ k = R at hH ⊢
  generalize 3 ^ k = P at hB hH
  generalize 2 ^ (x - 1) = Q at hH ⊢
  omega

theorem halfgap_descent {c c' x y k H t : Nat} (hx : 1 ≤ x) (hk : k ≤ y) (hH : 2 * H + 2 ^ x = c * 3 ^ y + 1)
    (ht : H = 2 * t + Bq k) (hc : 2 * c' + 1 = c * 3 ^ (y - k)) (hole : ∀ d, ¬ InA d H)
    (hsize : t < Bq (k + 1) ∨ (t % 2 = k % 2 ∧ t < Bq (k + 2))) :
    (∀ d, ¬ InA d t) ∧ 2 * t + 2 ^ (x - 1) = c' * 3 ^ k + 1 :=
  ⟨T_descent hole ht hsize, halfgap_column hx hk hH ht hc⟩

#print axioms halfgap_column
#print axioms halfgap_descent

end RelaxedCollatz.Hole35Light
