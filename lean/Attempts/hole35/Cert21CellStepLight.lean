import Attempts.hole35.DownStaircaseLight

/-!
# Track `hole35`, round 411 (ledger A935): DOWN steps map CERT21 cells to CERT21 cells — the first cell is irreducible

Paper: notes §1901–§1904.  A CERT21 cell for `N` (A921) is, with `x = h − 2` and `c = K' = (27N + 21)/4`, a point with
`4c·3^y < 4·2^x < (4c + 3)·3^y` (i.e. `2^h/3^m ∈ (K, K + 3)`).

* `cell_step_cell` : if `(x, y)` is a cell, `3^k ≤ 2^j` (upper step), and the DOWN target is admissible
  (`c·3^(y−k) < 2^(x−j)`), then `(x − j, y − k)` is again a cell of the same `N`.
So every DOWN staircase step from a cell of `N` lands on a smaller cell of `N`: the descent cannot leave the cell set,
and the FIRST (smallest) cell of `N` admits no step at all — CERT21 at the first cell is irreducible for the staircase
machinery (the mirror of the best-approximant bases of A933).
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem cell_step_cell {c x y j k : Nat} (hky : k ≤ y) (hjx : j ≤ x)
    (hcell : 4 * 2 ^ x < (4 * c + 3) * 3 ^ y) (hup : 3 ^ k ≤ 2 ^ j) (hadm : c * 3 ^ (y - k) < 2 ^ (x - j)) :
    4 * c * 3 ^ (y - k) < 4 * 2 ^ (x - j) ∧ 4 * 2 ^ (x - j) < (4 * c + 3) * 3 ^ (y - k) := by
  refine ⟨by rw [mul_assoc]; omega, ?_⟩
  have e1 : 3 ^ y = 3 ^ (y - k) * 3 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  have e2 : 2 ^ x = 2 ^ (x - j) * 2 ^ j := by rw [← Nat.pow_add]; congr 1; omega
  rw [e1, e2] at hcell
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  have h1 : (4 * c + 3) * (3 ^ (y - k) * 3 ^ k) ≤ (4 * c + 3) * 3 ^ (y - k) * 2 ^ j := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_left _ hup
  have h2 : 4 * 2 ^ (x - j) * 2 ^ j < (4 * c + 3) * 3 ^ (y - k) * 2 ^ j := by
    calc 4 * 2 ^ (x - j) * 2 ^ j = 4 * (2 ^ (x - j) * 2 ^ j) := by ring
      _ < (4 * c + 3) * (3 ^ (y - k) * 3 ^ k) := hcell
      _ ≤ (4 * c + 3) * 3 ^ (y - k) * 2 ^ j := h1
  exact Nat.lt_of_mul_lt_mul_right h2

#print axioms cell_step_cell

end RelaxedCollatz.Hole35Light
