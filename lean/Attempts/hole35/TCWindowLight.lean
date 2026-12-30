import Attempts.hole35.MinusTransferLight

/-!
# Track `hole35`, round 437 (ledger A961): the TC thin-hole window — on every line, TC thin holes are bounded

Paper: notes §2001–§2004.  A960 closed the line route and pointed at thin holes.  For TC-shaped points
`2δ − 1 = 2^a + 5·3^(k−1)` (A938) the RB column `k − 2` rescue is `δ = 2y + B_(k−2)` with the coefficient-7 two-unit
point `2y = 2^(a−1) + 7·3^(k−2) + 1` (`tc_member_K7`).  The coefficient-7 family has the exact-zero base `2^6 = 7·3^2 + 1`
(`z = 0`, A943), the line raise (A948) and the A/B walks (A940), all with the row margin `R ≤ v_b`, so:

* `tc_window` : every TC point on line `d = a − k` is a member once `k ≥ 7 − d` (`d ≤ 2`, via A-moves) or
  `k ≥ 2d + 1` (via `p = d − 2` line raises).  **TC thin holes on line `d` satisfy `k ≤ max(6 − d, 2d)`, at all levels.**
  (Census TC thin holes: lines `d = 2…6`, all inside.)
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem tc_member_K7 {a k δ y : Nat} (ha : 2 ≤ a) (hk : 3 ≤ k)
    (hδ : 2 * δ = 2 ^ a + 5 * 3 ^ (k - 1) + 1) (hy : 2 * y = 2 ^ (a - 1) + 7 * 3 ^ (k - 2) + 1)
    (hRB : RB y (k - 2)) : ∃ e, InA e δ := by
  have hB := two_Bq (k - 2)
  have e3 : 3 ^ (k - 1) = 3 * 3 ^ (k - 2) := by rw [← Nat.pow_succ']; congr 1; omega
  have e2 : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hid : δ = 2 * y + Bq (k - 2) := by omega
  rw [member_iff_RB]
  exact ⟨k - 2, RB.step (by omega) le_rfl hid hRB⟩

/-- **TC window**: TC points on line `d = a − k`, parametrised by `p` raises, `i` A-moves, `j` B-moves. -/
theorem tc_window (p i j : Nat) {a k δ : Nat} (ha : a = 7 + 3 * p + j) (hk : k = 5 + 2 * p + j + i)
    (hδ : 2 * δ = 2 ^ a + 5 * 3 ^ (k - 1) + 1) : ∃ e, InA e δ := by
  obtain ⟨z0, hr0, hz0⟩ := line_raise_iter (K := 7) (s := 6) (v := 2) (by norm_num) (rep_nil 3) (by norm_num) p
  set y := (2 ^ (a - 1) + 7 * 3 ^ (k - 2) + 1) / 2 with hydef
  have p2 : 2 ^ (a - 1) % 2 = 0 := by rw [show a - 1 = (a - 2) + 1 by omega, Nat.pow_succ]; simp
  have p3 : 3 ^ (k - 2) % 2 = 1 := Nat.pow_mod 3 (k - 2) 2 ▸ by simp
  have hy : 2 * y = 2 ^ (a - 1) + 7 * 3 ^ (k - 2) + 1 := by omega
  have hry := two_unit_K (K := 7) (zb := z0) (R := 0 + 2 * p) (sb := 6 + 3 * p) (vb := 2 + 2 * p) (i := i) (j := j)
    (y := y) (b := a - 1) (c := k - 2) (by omega) (hr0.mono le_rfl (by omega)) hz0 (by omega) (by omega) hy
  exact tc_member_K7 (by omega) (by omega) hδ hy (RB_of_Rep (hry.mono (by omega) le_rfl))

#print axioms tc_member_K7
#print axioms tc_window

end RelaxedCollatz.Hole35Light
