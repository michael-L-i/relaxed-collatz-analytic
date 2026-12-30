import Attempts.hole35.SegmentEndLight

/-!
# Track `hole35`, round 424 (ledger A948): the line-raising lemma — one base serves EVERY line (all coefficients)

Paper: notes §1953–§1956.  For the coefficient-`K` half-gap `2z + 2^s = K·3^v + 1`,
`z(K; s + 3, v + 2) = 9·z(K; s, v) + 4(2^(s−3) − 1)`, i.e. prepending the doubled digit `[s−3, s−3]`
(`2^3 = 8 < 9 = 3^2`).  It keeps a digit cap `≤ s − 3` and the row margin, and raises the line coordinate
`s − v − 1` by one.  This corrects A940/A943/A947: those walks do NOT need a new base per line.

* `line_raise`, `line_raise_iter` : any base with head `≤ s − 3` yields bases at `(s + 3p, v + 2p)` for all `p`.
* `segment_end_all` : **every** two-unit line `b = c + d`, `d ≥ 2`: `δ ∈ A` for all `c ≥ 2d + 8`
  (from `643 = mOf [7,7,4]`, `K = 13`).  So every two-unit line has a finite hole segment, `c < 2d + 8`.
* `LA_two_unit_all` : LA at column `n = c + 1` for every two-unit point with `c ≥ 2d + 13` (any line `d`).
* `NSP1_two_unit_all` : the NSP₁ partner `s + 3^(c+1)` is a member for every two-unit point with `c ≥ 2d + 9`
  (`K = 7`, base `28 = mOf [3,3]` at `(9, 4)`).
Remaining obstruction: the near-top-band window `c ∈ [~1.71 d, 2d + O(1))` (raised families have slope 2, the
top band slope `1/log₂(3/2) ≈ 1.71`).
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem line_raise {K z R H s v : Nat} (hs : 4 ≤ s) (hH : H ≤ s - 3) (hr : Rep z R H)
    (hz : 2 * z + 2 ^ s = K * 3 ^ v + 1) :
    Rep (3 * (3 * z + (2 ^ (s - 3) - 1)) + (2 ^ (s - 3) - 1)) (R + 2) (s - 3) ∧
    2 * (3 * (3 * z + (2 ^ (s - 3) - 1)) + (2 ^ (s - 3) - 1)) + 2 ^ (s + 3) = K * 3 ^ (v + 2) + 1 := by
  refine ⟨?_, ?_⟩
  · have h1 := rep_cons hr hH (by omega)
    have h2 := rep_cons h1 le_rfl (by omega)
    exact h2.mono (by omega) le_rfl
  · have e1 : 2 ^ s = 8 * 2 ^ (s - 3) := by
      rw [show s = (s - 3) + 3 by omega, Nat.pow_add]; norm_num; ring
    have e2 : 2 ^ (s + 3) = 64 * 2 ^ (s - 3) := by
      rw [show s + 3 = (s - 3) + 6 by omega, Nat.pow_add]; norm_num; ring
    have e3 : K * 3 ^ (v + 2) = 9 * (K * 3 ^ v) := by rw [Nat.pow_add]; ring
    have hp : 1 ≤ 2 ^ (s - 3) := Nat.one_le_two_pow
    rw [e1] at hz; rw [e2, e3]
    generalize 2 ^ (s - 3) = P at hz hp ⊢
    generalize K * 3 ^ v = Q at hz ⊢
    omega

theorem line_raise_iter {K zb R s v : Nat} (hs : 4 ≤ s) (hb : Rep zb R (s - 3))
    (hz : 2 * zb + 2 ^ s = K * 3 ^ v + 1) :
    ∀ p, ∃ z, Rep z (R + 2 * p) (s + 3 * p - 3) ∧ 2 * z + 2 ^ (s + 3 * p) = K * 3 ^ (v + 2 * p) + 1 := by
  intro p
  induction p with
  | zero => exact ⟨zb, by simpa using hb, by simpa using hz⟩
  | succ p ih =>
    obtain ⟨z, hr, hzp⟩ := ih
    obtain ⟨h1, h2⟩ := line_raise (s := s + 3 * p) (by omega) (by omega) hr hzp
    refine ⟨_, h1.mono (by omega) (by omega), ?_⟩
    rw [show s + 3 * (p + 1) = s + 3 * p + 3 by ring, show v + 2 * (p + 1) = v + 2 * p + 2 by ring]
    exact h2

theorem base643' : Rep 643 3 10 := ⟨[7, 7, 4], by decide, by decide, by simp, by decide⟩
theorem base28 : Rep 28 2 6 := ⟨[3, 3], by decide, by decide, by simp, by decide⟩

/-- **Every two-unit line has a finite hole segment**: line `d ≥ 2`, all `c ≥ 2d + 8`. -/
theorem segment_end_all (c d δ : Nat) (hd : 2 ≤ d) (hc : 2 * d + 8 ≤ c)
    (hδ : 2 * δ = 2 ^ (c + d) + 3 ^ c + 1) : ∃ e, InA e δ := by
  obtain ⟨z, hr, hz⟩ := line_raise_iter (K := 13) (s := 13) (v := 6) (by norm_num) base643' (by norm_num) (d - 2)
  exact two_unit_member_K13 (zb := z) (R := 3 + 2 * (d - 2)) (sb := 13 + 3 * (d - 2)) (vb := 6 + 2 * (d - 2))
    (i := 2) (j := c - 2 * d - 8) (by omega) (hr.mono le_rfl (by omega)) (by omega) hz (by omega) (by omega)
    (by omega) (by omega) hδ

/-- LA at the first column for every two-unit point with `c ≥ 2d + 13`, on every line. -/
theorem LA_two_unit_all (c d t : Nat) (hc : 2 * d + 13 ≤ c) (ht : 2 * t = 2 ^ (c + d) + 3 ^ c + 1) :
    RB (t + 2 * 3 ^ (c + 1 + 2 * 0)) (c + 1 + 2 * 0) := by
  obtain ⟨z, hr, hz⟩ := line_raise_iter (K := 13) (s := 13) (v := 6) (by norm_num) base643' (by norm_num) d
  exact LA_two_unit (K := 13) (m := 0) (zb := z) (R := 3 + 2 * d) (sb := 13 + 3 * d) (vb := 6 + 2 * d) (i := 6)
    (j := c - 2 * d - 13) (b := c + d) (by norm_num) (by omega) (hr.mono le_rfl (by omega)) hz (by omega)
    (by omega) (by omega) ht

/-- The NSP₁ partner `s + 3^(c+1)` of every two-unit point with `c ≥ 2d + 9` is a member (`K = 7`). -/
theorem NSP1_two_unit_all (c d s : Nat) (hc : 2 * d + 9 ≤ c) (hs : 2 * s = 2 ^ (c + d) + 3 ^ c + 1) :
    ∃ e, InA e (s + 3 ^ (c + 1)) := by
  obtain ⟨z, hr, hz⟩ := line_raise_iter (K := 7) (s := 9) (v := 4) (by norm_num) base28 (by norm_num) d
  refine member_of_Rep (two_unit_K (K := 7) (zb := z) (R := 2 + 2 * d) (sb := 9 + 3 * d) (vb := 4 + 2 * d)
    (i := 4) (j := c - 2 * d - 9) (b := c + d) (c := c) (by omega) (hr.mono le_rfl (by omega)) hz (by omega)
    (by omega) ?_)
  have : 3 ^ (c + 1) = 3 * 3 ^ c := by rw [Nat.pow_succ]; ring
  omega

#print axioms line_raise
#print axioms line_raise_iter
#print axioms segment_end_all
#print axioms LA_two_unit_all
#print axioms NSP1_two_unit_all

end RelaxedCollatz.Hole35Light
