import Attempts.hole35.W5SegmentLight

/-!
# Track `hole35`, round 433 (ledger A957): plus lines reduce to minus lines by a head peel — `ζ = 3^c + 17·2^i`

Paper: notes §1985–§1988.  A956 found that all raising machinery acts on minus lines `ζ = 3^c − w·2^i` and left plus
lines (`W > 0`, not a power of 2) open.  Upper twisted staircases raise the line by `≥ 0.585·k`, so from a base they
reach only boundedly many levels per line (exact obstruction).  Instead:

* `peel_plus` : if `2z + w'·2^s = K·3^v + 1` (minus form) and `3w' + W = 2^m`, then `y = 3z + (2^(s+m−1) − 1)` satisfies
  `2y = W·2^s + K·3^(v+1) + 1` (plus form) — one prepended head digit converts minus `w'` into plus `W`.
* `plus_line_member_K13` : a plus-line point `2δ = W·2^i + 3^c + 1` is a member if the plus coefficient-13 point
  `2y = W·2^(i−1) + 13·3^(c−3) + 1` has `≤ c − 3` rows.
* `segment_end_plus17` : `W = 17 = 2^5 − 3·5`, so the `w' = 5` chain of A956 closes the plus line: every point of
  `ζ = 3^c + 17·2^i` on line `d = i − c = 5 + 7p + q` with `c ≥ 17 + 12p + 2q` is a member.  **Every plus line `W = 17`
  (`d ≥ 5`) has a finite hole segment, at all levels.**
In general a plus line `W` inherits the machinery of any minus line `w' = (2^m − W)/3`.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem peel_plus {K w' W z R H s v m : Nat} (hm : 1 ≤ s + m - 1) (hH : H ≤ s + m - 1) (hsm : 1 ≤ s + m)
    (hr : Rep z R H) (hz : 2 * z + w' * 2 ^ s = K * 3 ^ v + 1) (hW : 3 * w' + W = 2 ^ m) :
    Rep (3 * z + (2 ^ (s + m - 1) - 1)) (R + 1) (s + m - 1) ∧
    2 * (3 * z + (2 ^ (s + m - 1) - 1)) = W * 2 ^ s + K * 3 ^ (v + 1) + 1 := by
  refine ⟨rep_cons hr hH hm, ?_⟩
  have e1 : 2 ^ (s + m) = 2 * 2 ^ (s + m - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have e2 : 2 ^ (s + m) = 2 ^ m * 2 ^ s := by rw [Nat.pow_add]; ring
  have e3 : K * 3 ^ (v + 1) = 3 * (K * 3 ^ v) := by rw [Nat.pow_succ]; ring
  have hp : 1 ≤ 2 ^ (s + m - 1) := Nat.one_le_two_pow
  have h4 : (3 * w' + W) * 2 ^ s = 2 ^ m * 2 ^ s := by rw [hW]
  rw [e3]
  have h5 : 3 * (w' * 2 ^ s) + W * 2 ^ s = 2 * 2 ^ (s + m - 1) := by
    rw [← e1, e2, ← h4]; ring
  generalize 2 ^ (s + m - 1) = P at hp h5 ⊢
  generalize w' * 2 ^ s = A at hz h5
  generalize W * 2 ^ s = Bw at h5 ⊢
  generalize K * 3 ^ v = Q at hz ⊢
  omega

theorem plus_line_member_K13 {W i c δ y : Nat} (hi : 1 ≤ i) (hc : 4 ≤ c)
    (hδ : 2 * δ = W * 2 ^ i + 3 ^ c + 1) (hy : 2 * y = W * 2 ^ (i - 1) + 13 * 3 ^ (c - 3) + 1)
    (hRB : RB y (c - 3)) : ∃ e, InA e δ := by
  have hB := two_Bq (c - 3)
  have e3 : 3 ^ c = 27 * 3 ^ (c - 3) := by
    rw [show c = (c - 3) + 3 by omega, Nat.pow_add]; norm_num; ring
  have e2 : W * 2 ^ i = 2 * (W * 2 ^ (i - 1)) := by
    rw [show i = (i - 1) + 1 by omega, Nat.pow_succ]; simp only [Nat.add_sub_cancel]; ring
  have hid : δ = 2 * y + Bq (c - 3) := by omega
  rw [member_iff_RB]
  exact ⟨c - 3, RB.step (by omega) le_rfl hid hRB⟩

/-- **Every plus line `ζ = 3^c + 17·2^i` (`d ≥ 5`) has a finite hole segment.** -/
theorem segment_end_plus17 (p q n : Nat) {i c δ : Nat} (hi : i = 22 + 19 * p + 3 * q + n)
    (hc : c = 17 + 12 * p + 2 * q + n) (hδ : 2 * δ = 17 * 2 ^ i + 3 ^ c + 1) : ∃ e, InA e δ := by
  obtain ⟨z1, hr1, hz1⟩ := iter1912_w5 (K := 13) (s := 14) (v := 8) (by norm_num) base1687 (by norm_num) p
  obtain ⟨z2, hr2, hz2⟩ := iter32_w5 (K := 13) (s := 14 + 19 * p) (v := 8 + 12 * p) (by omega)
    (hr1.mono le_rfl (by omega)) hz1 q
  obtain ⟨z3, hr3, hz3⟩ := w5_raise (K := 13) (s := 14 + 19 * p + 3 * q) (v := 8 + 12 * p + 2 * q) (by omega)
    (by omega) hr2 hz2 n
  obtain ⟨hry, hy⟩ := peel_plus (W := 17) (m := 5) (by omega) (by omega) (by omega) hr3 hz3 (by norm_num)
  have hRB : RB (3 * z3 + (2 ^ (14 + 19 * p + 3 * q + (n + 7) + 5 - 1) - 1)) (c - 3) :=
    RB_of_Rep (hry.mono (by omega) le_rfl)
  refine plus_line_member_K13 (by omega) (by omega) hδ ?_ hRB
  rw [hy, show i - 1 = 14 + 19 * p + 3 * q + (n + 7) by omega,
    show c - 3 = 8 + 12 * p + 2 * q + (n + 5) + 1 by omega]

#print axioms peel_plus
#print axioms plus_line_member_K13
#print axioms segment_end_plus17

end RelaxedCollatz.Hole35Light
