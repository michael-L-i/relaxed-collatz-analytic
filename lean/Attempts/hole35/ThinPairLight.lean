import Attempts.hole35.TCWindowLight

/-!
# Track `hole35`, round 440 (ledger A964): a thin lift survives only through an opposite-parity hole pair

Paper: notes §2005–§2008.  Let `t` be a hole with `t = 2r + B_(k−2)` (its top column is `k − 2`, i.e. `t < B_k`) and
let `δ = 2t + B_k` be its minimal same-parity lift (A939/A962).  Then
`δ = 2·(t + 2·3^(k−2)) + B_(k−2)` and `t + 2·3^(k−2) = 2·(r + 3^(k−2)) + B_(k−2)`.

* `thin_lift_of_pair` : if `r ≡ k − 1 (mod 2)` and `r + 3^(k−2)` is a member, then `δ` is a member (row-parity
  `rows_auto` applies to `r + 3^(k−2) < B_k`).
So every surviving thin lift in this regime forces the **opposite-parity hole pair `(r, r + 3^(k−2))`** — the
attracted pair type of A942 (census: all 13 such thin holes; 12 long-W cases with the pair still survive via deeper
columns, so the pair is necessary, not sufficient).
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem thin_lift_of_pair {t r k : Nat} (hk : 5 ≤ k) (ht : t = 2 * r + Bq (k - 2)) (htk : t < Bq k)
    (hpar : r % 2 = (k - 1) % 2) (hA : ∃ c, InA c (r + 3 ^ (k - 2))) : ∃ c, InA c (2 * t + Bq k) := by
  have b2 := two_Bq (k - 2)
  have hBk : Bq k = 9 * Bq (k - 2) + 4 := by
    rw [show k = (k - 2) + 1 + 1 by omega]
    show 3 * (3 * Bq (k - 2) + 1) + 1 = 9 * Bq (k - 2) + 4
    ring
  have h3 : 3 ^ (k - 2) % 2 = 1 := Nat.pow_mod 3 (k - 2) 2 ▸ by simp
  have hRB : RB (r + 3 ^ (k - 2)) (k - 2) :=
    RB_of_parity hA (by rw [show k - 2 + 2 = k by omega]; omega) (by omega)
  have hy : RB (t + 2 * 3 ^ (k - 2)) (k - 2) := RB.step (by omega) le_rfl (by omega) hRB
  rw [member_iff_RB]
  exact ⟨k - 2, RB.step (by omega) le_rfl (lift_k2_identity t k (by omega)) hy⟩

#print axioms thin_lift_of_pair

end RelaxedCollatz.Hole35Light
