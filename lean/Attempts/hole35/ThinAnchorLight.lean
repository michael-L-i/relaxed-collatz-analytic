import Attempts.hole35.NSPSplitLight

/-!
# Track `hole35`, round 421 (ledger A945): the thin-anchored pair statement for TC-shaped thin holes (all levels)

Paper: notes §1941–§1944.  The surviving thin branch of A944 asks, for a thin hole `δ = 2t + B_k`, that the partner
`t + 4·3^k` is not a hole.  For TC-shaped thin holes (`2δ − 1 = 2^a + 5·3^(k−1)`, A938) the parent is the two-unit
point `2t = 2^b + 3^c + 1` (`b = a − 1`, `c = k − 1`), and `2(t + 4·3^(c+1)) = 2^b + 25·3^c + 1`: a coefficient-25
two-unit point, so the coefficient-independent walk `two_unit_K` (A943) applies.

* `thin_anchor_25_a` : lines `b = c + d`, `d ≤ 4`, all `c ≥ 6 − d` (base `6 = mOf [2,1]`, `2·6 + 2^6 = 25·3 + 1`).
* `thin_anchor_25_b` : lines `d ≤ 6`, all `c ≥ 12 − d` (base `990 = mOf [6,6,3,3,2,1]` at `(12, 5)`).
* `thin_anchor_25_c` : lines `d ≤ 9`, all `c ≥ 20 − d` (base `213825 = mOf [14,14,11,11,8,4,4,4,1]` at `(20, 10)`).
Census TC thin holes live on lines `d = 2 … 6`.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem base6 : Rep 6 2 5 := ⟨[2, 1], by decide, by decide, by simp, by decide⟩
theorem base990 : Rep 990 6 11 := ⟨[6, 6, 3, 3, 2, 1], by decide, by decide, by simp, by decide⟩
theorem base213825 : Rep 213825 9 19 :=
  ⟨[14, 14, 11, 11, 8, 4, 4, 4, 1], by decide, by decide, by simp, by decide⟩

private theorem eq25 (c t : Nat) (b : Nat) (ht : 2 * t = 2 ^ b + 3 ^ c + 1) :
    2 * (t + 4 * 3 ^ (c + 1)) = 2 ^ b + 25 * 3 ^ c + 1 := by
  have : 3 ^ (c + 1) = 3 * 3 ^ c := by rw [Nat.pow_succ]; ring
  omega

theorem thin_anchor_25_a (c d t : Nat) (hd : d ≤ 4) (hc : 6 ≤ c + d) (ht : 2 * t = 2 ^ (c + d) + 3 ^ c + 1) :
    ∃ e, InA e (t + 4 * 3 ^ (c + 1)) :=
  member_of_Rep (two_unit_K (K := 25) (zb := 6) (R := 2) (sb := 6) (vb := 1) (i := 4 - d) (j := c + d - 6)
    (b := c + d) (c := c) (by norm_num) base6 (by norm_num) (by omega) (by omega) (eq25 c t _ ht))

theorem thin_anchor_25_b (c d t : Nat) (hd : d ≤ 6) (hc : 12 ≤ c + d) (ht : 2 * t = 2 ^ (c + d) + 3 ^ c + 1) :
    ∃ e, InA e (t + 4 * 3 ^ (c + 1)) :=
  member_of_Rep (two_unit_K (K := 25) (zb := 990) (R := 6) (sb := 12) (vb := 5) (i := 6 - d) (j := c + d - 12)
    (b := c + d) (c := c) (by norm_num) base990 (by norm_num) (by omega) (by omega) (eq25 c t _ ht))

theorem thin_anchor_25_c (c d t : Nat) (hd : d ≤ 9) (hc : 20 ≤ c + d) (ht : 2 * t = 2 ^ (c + d) + 3 ^ c + 1) :
    ∃ e, InA e (t + 4 * 3 ^ (c + 1)) :=
  member_of_Rep (two_unit_K (K := 25) (zb := 213825) (R := 9) (sb := 20) (vb := 10) (i := 9 - d)
    (j := c + d - 20) (b := c + d) (c := c) (by norm_num) base213825 (by norm_num) (by omega) (by omega)
    (eq25 c t _ ht))

#print axioms thin_anchor_25_a
#print axioms thin_anchor_25_b
#print axioms thin_anchor_25_c

end RelaxedCollatz.Hole35Light
