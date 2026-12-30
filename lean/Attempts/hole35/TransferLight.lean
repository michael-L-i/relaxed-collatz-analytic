import Attempts.hole35.PlusLineLight

/-!
# Track `hole35`, round 434 (ledger A958): transfer between line families — every plus line `W = 3 + 2^a` (`a ≥ 2`)

Paper: notes §1989–§1992.  Prepending one head digit `h = s + a − 1` to a plus-form coefficient-`K` point
`2y = W·2^s + K·3^v + 1` gives a plus-form point of the family `W'' = 3W + 2^a` one level up (one line down):

* `plus_transfer` : `Rep y R H`, `H ≤ s + a − 1` ⟹ `Y = 3y + (2^(s+a−1) − 1)` has `Rep Y (R+1) (s+a−1)` and
  `2Y = (3W + 2^a)·2^s + K·3^(v+1) + 1`.  (Minus analogue: `w ↦ 3w − 2^a`.)
* `plus_line_all` : starting from the two-unit family (`W = 1`, which has along-line B-moves and line-lowering A-moves,
  A940) and the raising chain of A949, the plus-`(3 + 2^a)` line points `2δ = (3+2^a)·2^(b+1) + 3^(c+4) + 1` are
  members for `b = 10 + 103P + 19p + 3q + j`, `c = 4 + 65P + 12p + 2q + j + i + 1` (all `P p q i j`).  The free `i`
  (A-moves) reaches every line BELOW the raised base, the free `j` (B-moves) every level above it: **every line of the
  plus families `W = 7, 11, 19, 35, …` (`3 + 2^a`, `a ≥ 2`) has a finite hole segment**, lines `d ≤ 2` included.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem plus_transfer {K W y R H s v a : Nat} (ha : 1 ≤ s + a - 1) (hH : H ≤ s + a - 1) (hsa : 1 ≤ a)
    (hr : Rep y R H) (hy : 2 * y = W * 2 ^ s + K * 3 ^ v + 1) :
    Rep (3 * y + (2 ^ (s + a - 1) - 1)) (R + 1) (s + a - 1) ∧
    2 * (3 * y + (2 ^ (s + a - 1) - 1)) = (3 * W + 2 ^ a) * 2 ^ s + K * 3 ^ (v + 1) + 1 := by
  refine ⟨rep_cons hr hH ha, ?_⟩
  have e1 : 2 ^ (s + a) = 2 * 2 ^ (s + a - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have e2 : (3 * W + 2 ^ a) * 2 ^ s = 3 * (W * 2 ^ s) + 2 ^ (s + a) := by rw [Nat.pow_add]; ring
  have e3 : K * 3 ^ (v + 1) = 3 * (K * 3 ^ v) := by rw [Nat.pow_succ]; ring
  have hp : 1 ≤ 2 ^ (s + a - 1) := Nat.one_le_two_pow
  rw [e2, e3, e1]
  generalize 2 ^ (s + a - 1) = P at hp ⊢
  generalize W * 2 ^ s = A at hy ⊢
  generalize K * 3 ^ v = Q at hy ⊢
  omega

/-- **Every line of the plus family `W = 3 + 2^a` (`a ≥ 2`)**, via the two-unit family and one transfer. -/
theorem plus_line_all (a P p q i j : Nat) (ha : 2 ≤ a) {b c δ : Nat}
    (hb : b = 10 + 103 * P + 19 * p + 3 * q + j) (hc : c = 4 + 65 * P + 12 * p + 2 * q + j + i + 1)
    (hδ : 2 * δ = (3 + 2 ^ a) * 2 ^ (b + 1) + 3 ^ (c + 4) + 1) : ∃ e, InA e δ := by
  obtain ⟨z0, hr0, hz0⟩ := stair10365_iter (K := 13) (s := 10) (v := 4) (by norm_num) base15' (by norm_num) P
  obtain ⟨z1, hr1, hz1⟩ := stair1912_iter (K := 13) (s := 10 + 103 * P) (v := 4 + 65 * P) (by omega)
    (hr0.mono le_rfl (by omega)) hz0 p
  obtain ⟨z2, hr2, hz2⟩ := line_raise_iter (K := 13) (s := 10 + 103 * P + 19 * p) (v := 4 + 65 * P + 12 * p)
    (by omega) (hr1.mono le_rfl (by omega)) hz1 q
  -- the plus-1 coefficient-13 point at (b, c)
  set y := (2 ^ b + 13 * 3 ^ c + 1) / 2 with hydef
  have p2 : 2 ^ b % 2 = 0 := by rw [show b = (b - 1) + 1 by omega, Nat.pow_succ]; simp
  have p3 : 3 ^ c % 2 = 1 := Nat.pow_mod 3 c 2 ▸ by simp
  have hy : 2 * y = 2 ^ b + 13 * 3 ^ c + 1 := by omega
  have hry := two_unit_K (K := 13) (zb := z2) (R := 3 + 65 * P + 12 * p + 2 * q)
    (sb := 10 + 103 * P + 19 * p + 3 * q) (vb := 4 + 65 * P + 12 * p + 2 * q) (i := i) (j := j) (y := y)
    (b := b) (c := c) (by omega) (hr2.mono le_rfl (by omega)) hz2 (by omega) (by omega) hy
  have hy' : 2 * y = 1 * 2 ^ b + 13 * 3 ^ c + 1 := by rw [one_mul]; exact hy
  obtain ⟨hrY, hY⟩ := plus_transfer (a := a) (by omega) (by omega) (by omega) hry hy'
  refine plus_line_member_K13 (W := 3 + 2 ^ a) (i := b + 1) (c := c + 4) (by omega) (by omega) hδ ?_
    (RB_of_Rep (hrY.mono (by omega) le_rfl))
  rw [hY, show b + 1 - 1 = b by omega, show c + 4 - 3 = c + 1 by omega]

#print axioms plus_transfer
#print axioms plus_line_all

end RelaxedCollatz.Hole35Light
