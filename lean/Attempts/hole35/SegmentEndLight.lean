import Attempts.hole35.NSPDescentLight

/-!
# Track `hole35`, round 423 (ledger A947): the hole-tree child rule on two-unit lines — exact segment ends, all levels

Paper: notes §1949–§1952.  Two-unit points `2δ = 2^b + 3^c + 1` form offset-0 opposite-parity child chains
(`(b−1, c−1)` is the T-parent).  Holes on a line are an initial segment above its root (A938).  The segment ENDS where
the RB column `c − 3` rescues `δ`: `δ = 2y + B_(c−3)` with the coefficient-13 point `2y = 2^(b−1) + 13·3^(c−3) + 1`,
which needs `≤ c − 3` rows — a row-bounded coefficient-13 walk (census: exact on lines 1–4).

* `two_unit_member_K13` : a coefficient-13 base with `R ≤ v_b` rows gives `δ ∈ A` for every two-unit point it serves.
* `line_end_le3` : lines `b = c + d`, `d ≤ 3`, all `b ≥ 11`: `δ ∈ A` (base `15 = mOf [4]`, `2·15 + 2^10 = 13·3^4 + 1`).
* `line_end_4`   : lines `d ≤ 4`, all `b ≥ 14` (base `643 = mOf [7,7,4]` at `(13, 6)`).
* `line1_c9`     : the point `(10, 9)` (`δ = 10354 = 2·4995 + B_6`, `4995 = mOf [12,8,4]`).
With `TwoUnitLight` and the census this fixes the hole segments exactly: line 1: `c ∈ [2,8]`, line 2: `[3,8]`,
line 3: `[4,7]`, line 4: `[6,9]`, at all levels.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem two_unit_member_K13 {zb R sb vb i j b c δ : Nat} (hsb : 2 ≤ sb) (hbase : Rep zb R (sb - 1))
    (hR : R ≤ vb) (hzb : 2 * zb + 2 ^ sb = 13 * 3 ^ vb + 1) (hb : b - 1 = sb + j) (hc : c - 3 = vb + j + i + 1)
    (hb2 : 2 ≤ b) (hc3 : 3 ≤ c) (hδ : 2 * δ = 2 ^ b + 3 ^ c + 1) : ∃ e, InA e δ := by
  set y := (2 ^ (b - 1) + 13 * 3 ^ (c - 3) + 1) / 2 with hydef
  have p2 : 2 ^ (b - 1) % 2 = 0 := by
    rw [show b - 1 = (b - 1 - 1) + 1 by omega, Nat.pow_succ]; simp
  have p3 : 3 ^ (c - 3) % 2 = 1 := Nat.pow_mod 3 (c - 3) 2 ▸ by simp
  have hy : 2 * y = 2 ^ (b - 1) + 13 * 3 ^ (c - 3) + 1 := by omega
  have hrep := two_unit_K (K := 13) (y := y) (b := b - 1) (c := c - 3) hsb hbase hzb hb hc hy
  have hRB : RB y (c - 3) := RB_of_Rep (hrep.mono (by omega) le_rfl)
  have hB := two_Bq (c - 3)
  have e3 : 3 ^ c = 27 * 3 ^ (c - 3) := by
    rw [show c = (c - 3) + 3 by omega, Nat.pow_add]; norm_num; ring
  have e2 : 2 ^ b = 2 * 2 ^ (b - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hid : δ = 2 * y + Bq (c - 3) := by omega
  rw [member_iff_RB]
  exact ⟨c - 3, RB.step (by omega) le_rfl hid hRB⟩

theorem base15 : Rep 15 1 9 := ⟨[4], by simp, by simp, by simp, by decide⟩
theorem base643 : Rep 643 3 12 := ⟨[7, 7, 4], by decide, by decide, by simp, by decide⟩

theorem line_end_le3 (c d δ : Nat) (hd : d ≤ 3) (hb : 11 ≤ c + d) (hδ : 2 * δ = 2 ^ (c + d) + 3 ^ c + 1) :
    ∃ e, InA e δ :=
  two_unit_member_K13 (zb := 15) (R := 1) (sb := 10) (vb := 4) (i := 3 - d) (j := c + d - 11)
    (by norm_num) base15 (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) hδ

theorem line_end_4 (c d δ : Nat) (hd : d ≤ 4) (hb : 14 ≤ c + d) (hδ : 2 * δ = 2 ^ (c + d) + 3 ^ c + 1) :
    ∃ e, InA e δ :=
  two_unit_member_K13 (zb := 643) (R := 3) (sb := 13) (vb := 6) (i := 4 - d) (j := c + d - 14)
    (by norm_num) base643 (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega) hδ

theorem line1_c9 : ∃ e, InA e 10354 := by
  have h : Rep 4995 3 12 := ⟨[12, 8, 4], by decide, by decide, by simp, by decide⟩
  rw [member_iff_RB]
  exact ⟨6, RB.step (by norm_num) le_rfl (by decide) ((h.mono (by norm_num) le_rfl) |> RB_of_Rep)⟩

#print axioms two_unit_member_K13
#print axioms line_end_le3
#print axioms line_end_4
#print axioms line1_c9

end RelaxedCollatz.Hole35Light
