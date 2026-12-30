import Attempts.hole35.W711Light

/-!
# Track `hole35`, round 432 (ledger A956): every line `ζ = 3^c − 5·2^i` has a finite hole segment (all levels)

Paper: notes §1981–§1984.  A955 left open whether general (non-two-unit) lines have finite hole segments.  For `w = 5`:

* `w_line_member_K13` : a point of the MINUS line `2δ + w·2^i = 3^c + 1` (`ζ = 3^c − w·2^i`, i.e. A950's `W = −w`)
  is a member if the coefficient-13 point `2y + w·2^(i−1) = 13·3^(c−3) + 1` has `≤ c − 3` rows (`δ = 2y + B_(c−3)`; the A947 rescue, for every `w`).
* twisted staircases for `w = 5`: `(19,12)` (`cOf [14,9,8,3,0,…,0] = 2^3·5·(3^12 − 2^19)`) and `(3,2)` (`cOf [1,0] = 5`).
* `segment_end_w5` : from the single base `1687 = mOf [7,5,3,3,2,1,1]` (`2·1687 + 5·2^14 = 13·3^8 + 1`):
  `(19,12)^p`, then `(3,2)^q`, then one `g5` move (A953, any `k ≥ 5`) reach every point of line `d = i − c = 6 + 7p + q`
  with `c ≥ 16 + 12p + 2q`.  Hence **every line `ζ = 3^c − 5·2^i` with `d ≥ 6` has a finite hole segment**, at all levels, with
  `c < 16 + 12⌊(d−6)/7⌋ + 2((d−6) mod 7) ≤ (12/7)d + O(1)`.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem w_line_member_K13 {w i c δ y : Nat} (hi : 1 ≤ i) (hc : 4 ≤ c)
    (hδ : 2 * δ + w * 2 ^ i = 3 ^ c + 1) (hy : 2 * y + w * 2 ^ (i - 1) = 13 * 3 ^ (c - 3) + 1)
    (hRB : RB y (c - 3)) : ∃ e, InA e δ := by
  have hB := two_Bq (c - 3)
  have e3 : 3 ^ c = 27 * 3 ^ (c - 3) := by
    rw [show c = (c - 3) + 3 by omega, Nat.pow_add]; norm_num; ring
  have e2 : w * 2 ^ i = 2 * (w * 2 ^ (i - 1)) := by
    rw [show i = (i - 1) + 1 by omega, Nat.pow_succ]; simp only [Nat.add_sub_cancel]; ring
  have hid : δ = 2 * y + Bq (c - 3) := by omega
  rw [member_iff_RB]
  exact ⟨c - 3, RB.step (by omega) le_rfl hid hRB⟩

def e5s : List Nat := [14, 9, 8, 3, 0, 0, 0, 0, 0, 0, 0, 0]
theorem e5s_cOf : cOf e5s = 2 ^ 3 * (5 * (3 ^ 12 - 2 ^ 19)) := by decide
theorem e5s_pw : e5s.Pairwise (· ≥ ·) := by decide
theorem e5s_max : ∀ x ∈ e5s, x ≤ 14 := by decide
theorem e5t_cOf : cOf [1, 0] = 2 ^ 0 * (5 * (3 ^ 2 - 2 ^ 3)) := by decide

theorem iter1912_w5 {K zb R s v : Nat} (hs : 5 ≤ s) (hb : Rep zb R (s - 4))
    (hz : 2 * zb + 5 * 2 ^ s = K * 3 ^ v + 1) :
    ∀ p, ∃ z, Rep z (R + 12 * p) (s + 19 * p - 4) ∧ 2 * z + 5 * 2 ^ (s + 19 * p) = K * 3 ^ (v + 12 * p) + 1 := by
  intro p
  induction p with
  | zero => exact ⟨zb, by simpa using hb, by simpa using hz⟩
  | succ p ih =>
    obtain ⟨z, hr, hzp⟩ := ih
    obtain ⟨z', hr', hz'⟩ := stair_raise_w (s := s + 19 * p) (s0 := 3) (Me := 14) e5s_pw (by rfl) e5s_max e5s_cOf
      (by norm_num) (by omega) (by omega) hr hzp
    refine ⟨z', hr'.mono (by omega) (by omega), ?_⟩
    rw [show s + 19 * (p + 1) = s + 19 * p + 19 by ring, show v + 12 * (p + 1) = v + 12 * p + 12 by ring]
    exact hz'

theorem iter32_w5 {K zb R s v : Nat} (hs : 3 ≤ s) (hb : Rep zb R (s - 2))
    (hz : 2 * zb + 5 * 2 ^ s = K * 3 ^ v + 1) :
    ∀ q, ∃ z, Rep z (R + 2 * q) (s + 3 * q - 2) ∧ 2 * z + 5 * 2 ^ (s + 3 * q) = K * 3 ^ (v + 2 * q) + 1 := by
  intro q
  induction q with
  | zero => exact ⟨zb, by simpa using hb, by simpa using hz⟩
  | succ q ih =>
    obtain ⟨z, hr, hzp⟩ := ih
    obtain ⟨z', hr', hz'⟩ := stair_raise_w (s := s + 3 * q) (s0 := 0) (Me := 1) (by decide) (by rfl) (by decide)
      e5t_cOf (by norm_num) (by omega) (by omega) hr hzp
    refine ⟨z', hr'.mono (by omega) (by omega), ?_⟩
    rw [show s + 3 * (q + 1) = s + 3 * q + 3 by ring, show v + 2 * (q + 1) = v + 2 * q + 2 by ring]
    exact hz'

theorem base1687 : Rep 1687 7 10 := ⟨[7, 5, 3, 3, 2, 1, 1], by decide, by decide, by simp, by decide⟩

/-- **Every `w = 5` line has a finite hole segment**: line `d = 6 + 7p + q`, all `c ≥ 16 + 12p + 2q`. -/
theorem segment_end_w5 (p q n : Nat) {i c δ : Nat} (hi : i = 22 + 19 * p + 3 * q + n)
    (hc : c = 16 + 12 * p + 2 * q + n) (hδ : 2 * δ + 5 * 2 ^ i = 3 ^ c + 1) : ∃ e, InA e δ := by
  obtain ⟨z1, hr1, hz1⟩ := iter1912_w5 (K := 13) (s := 14) (v := 8) (by norm_num) base1687 (by norm_num) p
  obtain ⟨z2, hr2, hz2⟩ := iter32_w5 (K := 13) (s := 14 + 19 * p) (v := 8 + 12 * p) (by omega)
    (hr1.mono le_rfl (by omega)) hz1 q
  obtain ⟨z3, hr3, hz3⟩ := w5_raise (K := 13) (s := 14 + 19 * p + 3 * q) (v := 8 + 12 * p + 2 * q) (by omega)
    (by omega) hr2 hz2 n
  have hRB : RB z3 (c - 3) := RB_of_Rep (hr3.mono (by omega) le_rfl)
  refine w_line_member_K13 (y := z3) (by omega) (by omega) hδ ?_ hRB
  rw [show i - 1 = 14 + 19 * p + 3 * q + (n + 7) by omega, show c - 3 = 8 + 12 * p + 2 * q + (n + 5) by omega]
  omega

#print axioms w_line_member_K13
#print axioms iter1912_w5
#print axioms iter32_w5
#print axioms segment_end_w5

end RelaxedCollatz.Hole35Light
