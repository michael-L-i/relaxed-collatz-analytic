import Attempts.hole35.NegTrapLight

/-!
# Track `hole35`, round 364 (ledger A888): the sharp mirror cost bound

Paper: notes §1720–§1723.  A mirror walk `Q → Q_T` (relaxed `3x − 1` game, `b ↦ 3b − 1`, `b ↦ b/2`) with `m` halvings and
`v` triplings is a staircase identity `cOf l + 2^m Q_T = 3^v Q`.  Since `cOf l ≥ (3^v − 1)/2`, every such walk has
`2^(m+1) Q_T ≤ 3^v (2Q − 1) + 1`: ratio `≥ 2 Q_T / (2Q − 1)` (for `Q = Q_T = 1` this is `mr_rise_lower`).  The hypothesis
SHARP-HIT of notes §1722 asserts that this bound is attained (up to two extra triplings) for all large `m`.

* `mirror_cost_bound`.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

/-- **Sharp mirror cost bound.** -/
theorem mirror_cost_bound {m v Q QT : Nat} (l : List Nat) (hl : l.length = v)
    (he : cOf l + 2 ^ m * QT = 3 ^ v * Q) : 2 * (2 ^ m * QT) ≤ 3 ^ v * (2 * Q - 1) + 1 := by
  have h1 := cOf_eq l
  have h2 := two_Bq l.length
  rw [hl] at h1 h2
  rcases Nat.eq_zero_or_pos Q with hQ | hQ
  · subst hQ
    rw [Nat.mul_zero] at he
    have h0 : 2 ^ m * QT = 0 := by omega
    rw [h0]
    omega
  · have e : 3 ^ v * (2 * Q - 1) = 2 * (3 ^ v * Q) - 3 ^ v := by
      have : 2 * Q - 1 + 1 = 2 * Q := by omega
      have h3 : 3 ^ v * (2 * Q - 1) + 3 ^ v = 2 * (3 ^ v * Q) := by
        calc 3 ^ v * (2 * Q - 1) + 3 ^ v = 3 ^ v * (2 * Q - 1 + 1) := by ring
          _ = 3 ^ v * (2 * Q) := by rw [this]
          _ = 2 * (3 ^ v * Q) := by ring
      omega
    rw [e]
    have hQ' : 3 ^ v ≤ 3 ^ v * Q := Nat.le_mul_of_pos_right _ hQ
    generalize 3 ^ v * Q = A at *
    generalize 3 ^ v = B at *
    generalize 2 ^ m * QT = C at *
    omega

/-- Control: the `k = 10` return `MR_10_7` meets the bound with room (`2·2^10 ≤ 3^7 + 1`). -/
example : 2 * (2 ^ 10 * 1) ≤ 3 ^ 7 * (2 * 1 - 1) + 1 := by norm_num

#print axioms mirror_cost_bound

end RelaxedCollatz.Hole35Light
