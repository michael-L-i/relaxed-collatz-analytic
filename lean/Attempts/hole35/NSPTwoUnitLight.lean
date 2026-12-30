import Attempts.hole35.HolePairLight

/-!
# Track `hole35`, round 419 (ledger A943): NSP₁ for two-unit points — all levels, via exact zeros `2^s = 7·3^v + 1`

Paper: notes §1933–§1936.  For a two-unit point `2s = 2^b + 3^c + 1` (`s ≡ c + 1 mod 2`, so NSP₁'s column is
`m = c + 1 + 2e`), the NSP₁ partner `x = s + 3^m` satisfies `2x = 2^b + K·3^c + 1` with `K = 1 + 2·3^(m−c)`
(`7, 55, …`).  The coefficient-independent walk of A940 (`walkB_up`, `walkA_up`) gives:

* `two_unit_K` : a base `z_b` at `(s_b, v_b)` with digits `≤ s_b − 1` gives `y ∈ A` for every `2y = 2^b + K·3^c + 1`
  with `b = s_b + j`, `c = v_b + j + i + 1`.
* `NSP1_two_unit_7` : lines `b = c + d`, `d ≤ 3`, all `c ≥ 6 − d`: `s + 3^(c+1) ∈ A`
  (base `z = 0` from the exact zero `2^6 = 7·3^2 + 1`).
* `NSP1_two_unit_7'` : lines `d ≤ 5`, all `c ≥ 12 − d` (base `z = 504 = mOf [6,6,3,3]` at `(12, 6)`).
* `NSP1_two_unit_55` : lines `d ≤ 4`, all `c ≥ 5 − d`: `s + 3^(c+3) ∈ A` (base `z = 12 = mOf [2,2]`, `2^5 = 55 + 1 − 24`).
Both members and holes `s` are covered (membership of `x` is unconditional on these lines).
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem two_unit_K {K zb R sb vb i j y b c : Nat} (hsb : 2 ≤ sb) (hbase : Rep zb R (sb - 1))
    (hzb : 2 * zb + 2 ^ sb = K * 3 ^ vb + 1) (hb : b = sb + j) (hc : c = vb + j + i + 1)
    (hy : 2 * y = 2 ^ b + K * 3 ^ c + 1) : Rep y (R + j + i + 1) (b + 1) := by
  obtain ⟨z1, hz1, hr1⟩ := walkB_up hsb hbase hzb j
  obtain ⟨z2, hz2, hr2⟩ := walkA_up (show 1 ≤ sb + j by omega) (by omega) hr1 hz1 i
  have hY := rep_cons hr2 (show sb + j ≤ b + 1 by omega) (show 1 ≤ b + 1 by omega)
  have key : 3 * z2 + (2 ^ (b + 1) - 1) = y := by
    have ec : 3 ^ c = 3 * 3 ^ (vb + (j + i)) := by rw [hc, show vb + j + i + 1 = vb + (j + i) + 1 by ring, Nat.pow_succ]; ring
    have e2 : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ]; ring
    rw [show vb + j + i = vb + (j + i) by ring] at hz2
    rw [show sb + j = b by omega] at hz2
    have eK2 : K * 3 ^ c = 3 * (K * 3 ^ (vb + (j + i))) := by rw [ec]; ring
    have hp : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    rw [e2]
    generalize 2 ^ b = P at hz2 hy hp ⊢
    generalize K * 3 ^ (vb + (j + i)) = Q at hz2 eK2
    generalize K * 3 ^ c = C at eK2 hy
    omega
  rw [← key]; exact hY

theorem member_of_Rep {x R H : Nat} (h : Rep x R H) : ∃ c, InA c x :=
  (member_iff_RB x).2 ⟨R, RB_of_Rep h⟩

theorem rep_nil (H : Nat) : Rep 0 0 H := ⟨[], by simp, by simp, by simp, by simp [mOf]⟩

/-- NSP₁ partner for two-unit points, lines `d ≤ 3`, column `m = c + 1` (`K = 7`, zero base `2^6 = 7·9 + 1`). -/
theorem NSP1_two_unit_7 (c d s : Nat) (hd : d ≤ 3) (hc : 6 ≤ c + d) (hs : 2 * s = 2 ^ (c + d) + 3 ^ c + 1) :
    ∃ e, InA e (s + 3 ^ (c + 1)) := by
  refine member_of_Rep (two_unit_K (K := 7) (zb := 0) (R := 0) (sb := 6) (vb := 2) (i := 3 - d) (j := c + d - 6)
    (b := c + d) (c := c) (by norm_num) (rep_nil _) (by norm_num) (by omega) (by omega) ?_)
  have : 3 ^ (c + 1) = 3 * 3 ^ c := by rw [Nat.pow_succ]; ring
  omega

theorem base504 : Rep 504 4 11 := ⟨[6, 6, 3, 3], by decide, by decide, by simp, by decide⟩

/-- Lines `d ≤ 5`, column `m = c + 1` (`K = 7`, base `504` at `(12, 6)`: `2·504 + 2^12 = 7·3^6 + 1`). -/
theorem NSP1_two_unit_7' (c d s : Nat) (hd : d ≤ 5) (hc : 12 ≤ c + d) (hs : 2 * s = 2 ^ (c + d) + 3 ^ c + 1) :
    ∃ e, InA e (s + 3 ^ (c + 1)) := by
  refine member_of_Rep (two_unit_K (K := 7) (zb := 504) (R := 4) (sb := 12) (vb := 6) (i := 5 - d)
    (j := c + d - 12) (b := c + d) (c := c) (by norm_num) base504 (by norm_num) (by omega) (by omega) ?_)
  have : 3 ^ (c + 1) = 3 * 3 ^ c := by rw [Nat.pow_succ]; ring
  omega

theorem base12 : Rep 12 2 4 := ⟨[2, 2], by decide, by decide, by simp, by decide⟩

/-- Lines `d ≤ 4`, column `m = c + 3` (`K = 55`, base `12` at `(5, 0)`: `2·12 + 2^5 = 55 + 1`). -/
theorem NSP1_two_unit_55 (c d s : Nat) (hd : d ≤ 4) (hc : 5 ≤ c + d) (hs : 2 * s = 2 ^ (c + d) + 3 ^ c + 1) :
    ∃ e, InA e (s + 3 ^ (c + 3)) := by
  refine member_of_Rep (two_unit_K (K := 55) (zb := 12) (R := 2) (sb := 5) (vb := 0) (i := 4 - d)
    (j := c + d - 5) (b := c + d) (c := c) (by norm_num) base12 (by norm_num) (by omega) (by omega) ?_)
  have : 3 ^ (c + 3) = 27 * 3 ^ c := by rw [Nat.pow_add]; norm_num; ring
  omega

#print axioms two_unit_K
#print axioms NSP1_two_unit_7
#print axioms NSP1_two_unit_7'
#print axioms NSP1_two_unit_55

end RelaxedCollatz.Hole35Light
