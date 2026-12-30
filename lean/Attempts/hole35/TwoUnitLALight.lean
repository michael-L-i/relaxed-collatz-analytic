import Attempts.hole35.LiftBandLight

/-!
# Track `hole35`, round 416 (ledger A940): Lift Absorption for two-unit points — one base per line, all levels

Paper: notes §1921–§1924.  For a two-unit point `2t = 2^b + 3^c + 1` and `n = c + 1 + 2m`, the LA shift is
`y = t + 2·3^n = (2^(b+1) − 1) + 3z` with the coefficient-`K` half-gap `2z + 2^b = K·3^(c−1) + 1`,
`K = K_m = 1 + 4·3^(2m+1)` (13, 109, 973, …).  Two coefficient-independent moves peel a head digit of `z`:

* B : `z(s, v) = (2^(s−2) − 1) + 3·z(s − 1, v − 1)`   (the lag-(1,1) piece; `s` drops by 1)
* A : `z(s, v) = (2^s − 1) + 3·z(s, v − 1)`           (`s` kept)

Digit monotonicity allows exactly `A^i B^j` (downward).  Built upward from a base (`walkB_up`, `walkA_up`):

* `LA_two_unit` : a base `z_b` at `(s_b, v_b)` with `≤ v_b + 1` rows and digits `≤ s_b − 1` gives
  `t + 2·3^(c+1+2m)` with `≤ c + 1 + 2m` rows for EVERY two-unit point `b = s_b + j`, `c = v_b + j + i + 1`.
* Instances (all `c`, all levels): line `b = c + 1` and line `b = c + 2` at `n = c + 1` (`K = 13`, base `z = 3`),
  and lines `b = c + d`, `d ≤ 6`, at `n = c + 3` (`K = 109`, base `z = 36`).
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

/-- `x` has a nonincreasing digit list with digits in `[1, H]` and at most `R` rows. -/
def Rep (x R H : Nat) : Prop :=
  ∃ l : List Nat, l.Pairwise (· ≥ ·) ∧ (∀ y ∈ l, 1 ≤ y ∧ y ≤ H) ∧ l.length ≤ R ∧ mOf l = x

theorem Rep.mono {x R H R' H' : Nat} (h : Rep x R H) (hR : R ≤ R') (hH : H ≤ H') : Rep x R' H' := by
  obtain ⟨l, hp, hd, hl, hm⟩ := h
  exact ⟨l, hp, fun y hy => ⟨(hd y hy).1, le_trans (hd y hy).2 hH⟩, le_trans hl hR, hm⟩

theorem rep_cons {x R H h : Nat} (hr : Rep x R H) (hH : H ≤ h) (h1 : 1 ≤ h) :
    Rep (3 * x + (2 ^ h - 1)) (R + 1) h := by
  obtain ⟨l, hp, hd, hl, hm⟩ := hr
  refine ⟨h :: l, ?_, ?_, by simp; omega, by simp [mOf, hm]⟩
  · rw [List.pairwise_cons]
    exact ⟨fun y hy => le_trans (hd y hy).2 hH, hp⟩
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨h1, le_rfl⟩
    · exact ⟨(hd y hy).1, le_trans (hd y hy).2 hH⟩

theorem RB_of_Rep {x R H : Nat} (h : Rep x R H) : RB x R := by
  obtain ⟨l, hp, hd, hl, hm⟩ := h
  have := RB_complete H l hp (fun y hy => (hd y hy).1) (fun y hy => (hd y hy).2) R hl
  rwa [hm] at this

/-- Upward B-walk: the lag-(1,1) piece of half-gaps of any coefficient `K`. -/
theorem walkB_up {K zb R sb vb : Nat} (hsb : 2 ≤ sb) (hbase : Rep zb R (sb - 1))
    (hzb : 2 * zb + 2 ^ sb = K * 3 ^ vb + 1) :
    ∀ j, ∃ z, 2 * z + 2 ^ (sb + j) = K * 3 ^ (vb + j) + 1 ∧ Rep z (R + j) (sb + j - 1) := by
  intro j
  induction j with
  | zero => exact ⟨zb, by simpa using hzb, by simpa using hbase⟩
  | succ j ih =>
    obtain ⟨z, hz, hr⟩ := ih
    refine ⟨3 * z + (2 ^ (sb + j - 1) - 1), ?_, ?_⟩
    · have e1 : 2 ^ (sb + j) = 2 * 2 ^ (sb + j - 1) := by
        rw [← Nat.pow_succ']; congr 1; omega
      have e2 : 2 ^ (sb + (j + 1)) = 4 * 2 ^ (sb + j - 1) := by
        rw [show sb + (j + 1) = (sb + j - 1) + 2 by omega, Nat.pow_add]; ring
      have e3 : 3 ^ (vb + (j + 1)) = 3 * 3 ^ (vb + j) := by
        rw [show vb + (j + 1) = (vb + j) + 1 by omega, Nat.pow_succ]; ring
      have hp : 1 ≤ 2 ^ (sb + j - 1) := Nat.one_le_two_pow
      rw [e1] at hz; rw [e2, e3, show K * (3 * 3 ^ (vb + j)) = 3 * (K * 3 ^ (vb + j)) by ring]
      generalize 2 ^ (sb + j - 1) = P at hz hp ⊢
      generalize K * 3 ^ (vb + j) = Q at hz ⊢
      omega
    · have := rep_cons hr le_rfl (show 1 ≤ sb + j - 1 by omega)
      exact this.mono (by omega) (by omega)

/-- Upward A-walk: `s` fixed, `v` up by one per step. -/
theorem walkA_up {K z0 R H s v : Nat} (hs : 1 ≤ s) (hH : H ≤ s) (hr0 : Rep z0 R H)
    (hz0 : 2 * z0 + 2 ^ s = K * 3 ^ v + 1) :
    ∀ i, ∃ z, 2 * z + 2 ^ s = K * 3 ^ (v + i) + 1 ∧ Rep z (R + i) s := by
  intro i
  induction i with
  | zero => exact ⟨z0, by simpa using hz0, by simpa using hr0.mono le_rfl hH⟩
  | succ i ih =>
    obtain ⟨z, hz, hr⟩ := ih
    refine ⟨3 * z + (2 ^ s - 1), ?_, by simpa [Nat.add_assoc] using rep_cons hr le_rfl hs⟩
    have e3 : 3 ^ (v + (i + 1)) = 3 * 3 ^ (v + i) := by
      rw [show v + (i + 1) = (v + i) + 1 by omega, Nat.pow_succ]; ring
    have hp : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    rw [e3, show K * (3 * 3 ^ (v + i)) = 3 * (K * 3 ^ (v + i)) by ring]
    generalize 2 ^ s = P at hz hp ⊢
    generalize K * 3 ^ (v + i) = Q at hz ⊢
    omega

/-- **LA for two-unit points from one base.** -/
theorem LA_two_unit {K m zb R sb vb i j t b c : Nat} (hK : K = 1 + 4 * 3 ^ (2 * m + 1)) (hsb : 2 ≤ sb)
    (hbase : Rep zb R (sb - 1)) (hzb : 2 * zb + 2 ^ sb = K * 3 ^ vb + 1) (hR : R ≤ vb + 1)
    (hb : b = sb + j) (hc : c = vb + j + i + 1) (ht : 2 * t = 2 ^ b + 3 ^ c + 1) :
    RB (t + 2 * 3 ^ (c + 1 + 2 * m)) (c + 1 + 2 * m) := by
  obtain ⟨z1, hz1, hr1⟩ := walkB_up hsb hbase hzb j
  obtain ⟨z2, hz2, hr2⟩ := walkA_up (show 1 ≤ sb + j by omega) (by omega) hr1 hz1 i
  have hy := rep_cons hr2 (show sb + j ≤ b + 1 by omega) (show 1 ≤ b + 1 by omega)
  have key : 3 * z2 + (2 ^ (b + 1) - 1) = t + 2 * 3 ^ (c + 1 + 2 * m) := by
    have eK : K * 3 ^ c = 3 ^ c + 4 * 3 ^ (c + 1 + 2 * m) := by
      rw [hK, show c + 1 + 2 * m = (2 * m + 1) + c by ring, pow_add]; ring
    have ec : 3 ^ c = 3 * 3 ^ (vb + j + i) := by rw [hc, Nat.pow_succ]; ring
    have e2 : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ]; ring
    rw [show vb + j + i = vb + (j + i) by ring] at ec
    rw [show vb + j + i = vb + (j + i) by ring] at hz2
    have hsj : sb + j = b := by omega
    rw [hsj] at hz2
    have eK2 : K * 3 ^ c = 3 * (K * 3 ^ (vb + (j + i))) := by rw [ec]; ring
    have hp : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    rw [e2]
    generalize 2 ^ b = P at hz2 ht hp ⊢
    generalize K * 3 ^ (vb + (j + i)) = Q at hz2 eK2
    generalize 3 ^ (c + 1 + 2 * m) = W at eK ⊢
    generalize 3 ^ c = C at eK eK2 ht
    omega
  rw [← key]
  exact RB_of_Rep (hy.mono (by omega) le_rfl)

/-- Base `z = 3 = mOf [2]` at `(s_b, v_b) = (3, 0)`, coefficient 13. -/
theorem base13 : Rep 3 1 2 := ⟨[2], by simp, by simp, by simp, by decide⟩

/-- Base `z = 36 = mOf [4, 3]` at `(s_b, v_b) = (8, 1)`, coefficient 109. -/
theorem base109 : Rep 36 2 7 := ⟨[4, 3], by simp, by simp, by simp, by decide⟩

/-- **Line `b = c + 1`, all levels** (`n = c + 1`, `K = 13`). -/
theorem LA_line1 (c t : Nat) (hc : 2 ≤ c) (ht : 2 * t = 2 ^ (c + 1) + 3 ^ c + 1) :
    RB (t + 2 * 3 ^ (c + 1 + 2 * 0)) (c + 1 + 2 * 0) :=
  LA_two_unit (K := 13) (m := 0) (zb := 3) (R := 1) (sb := 3) (vb := 0) (i := 1) (j := c - 2)
    (b := c + 1) (by norm_num) (by norm_num) base13 (by norm_num) (by norm_num) (by omega) (by omega) ht

/-- **Line `b = c + 2`, all levels** (`n = c + 1`, `K = 13`). -/
theorem LA_line2 (c t : Nat) (hc : 1 ≤ c) (ht : 2 * t = 2 ^ (c + 2) + 3 ^ c + 1) :
    RB (t + 2 * 3 ^ (c + 1 + 2 * 0)) (c + 1 + 2 * 0) :=
  LA_two_unit (K := 13) (m := 0) (zb := 3) (R := 1) (sb := 3) (vb := 0) (i := 0) (j := c - 1)
    (b := c + 2) (by norm_num) (by norm_num) base13 (by norm_num) (by norm_num) (by omega) (by omega) ht

/-- **Lines `b = c + d`, `1 ≤ d ≤ 6`, all levels** at the next column `n = c + 3` (`K = 109`). -/
theorem LA_lines_m1 (c d t : Nat) (hd : d ≤ 6) (hc : 8 ≤ c + d) (ht : 2 * t = 2 ^ (c + d) + 3 ^ c + 1) :
    RB (t + 2 * 3 ^ (c + 1 + 2 * 1)) (c + 1 + 2 * 1) :=
  LA_two_unit (K := 109) (m := 1) (zb := 36) (R := 2) (sb := 8) (vb := 1) (i := 6 - d) (j := c + d - 8)
    (b := c + d) (by norm_num) (by norm_num) base109 (by norm_num) (by norm_num) (by omega) (by omega) ht

#print axioms walkB_up
#print axioms walkA_up
#print axioms LA_two_unit
#print axioms LA_line1
#print axioms LA_line2
#print axioms LA_lines_m1

end RelaxedCollatz.Hole35Light
