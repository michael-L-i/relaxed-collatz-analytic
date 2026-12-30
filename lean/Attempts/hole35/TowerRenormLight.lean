import Attempts.hole35.TowerEscLight

/-!
# Track `hole35`, round 381 (ledger A905): escape below `−2` — renormalization rules and Lemma F, kernel-checked

Paper: notes §1781–§1784.  States below `−2` are written `x = −2 − D/3^w`, i.e. `N = 2·3^w + D` (`D > 0` even).
The greedy walk (halve when the numerator is even, else triple) acts by three rules:

* `esc_S_hT` (`4 ∣ D`): `h` then `T` maps `(w, D) ↦ (w − 1, D/2)` (`u = D/3^w ↦ 3u/2`);
* `esc_S_half_small` (`D ≡ 2 mod 4`, `D/2 < 3^w`): `h` lands in `(−2, −1)` with even numerator — escape by Lemma E;
* `esc_S_half_big` (`D ≡ 2 mod 4`, `D/2 > 3^w`): `h` maps `(w, D) ↦ (w, D/2 − 3^w)` (`u ↦ u/2 − 1`).

Any terminating run of these rules is an escape proof.  `esc_lemmaF`: `D = 2^a·t` (`t` odd) with `a ≤ w`,
`t < 3^(w−a+1)` escapes (`a − 1` steps `hT`, then the small half).  `tower_lemmaF`: the endpoint `(0, 1)` class of the trap
value `λ = (3^j + 2^a t)/3^j` escapes under these conditions — covering every non-tower `q` with `a ≤ j`, `t = 1`.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem esc_S_half_small {w D : Nat} (hw : 1 ≤ w) (hD : D % 4 = 2) (hs : D / 2 < 3 ^ w) :
    Esc (2 * 3 ^ w + D) w := by
  have hodd : 3 ^ w % 2 = 1 := Nat.pow_mod 3 w 2 ▸ (by simp)
  refine Esc.half (by generalize 3 ^ w = P; omega) ?_
  refine esc_even_window (3 ^ w - D / 2) hw ?_ ?_ ?_
  · generalize 3 ^ w = P at hs ⊢; omega
  · generalize 3 ^ w = P at hs hodd ⊢; omega
  · generalize 3 ^ w = P at hs ⊢; omega

theorem esc_S_half_big {w D : Nat} (hD : D % 4 = 2) (hb : 3 ^ w < D / 2)
    (h : Esc (2 * 3 ^ w + (D / 2 - 3 ^ w)) w) : Esc (2 * 3 ^ w + D) w := by
  refine Esc.half (by generalize 3 ^ w = P; omega) ?_
  have e : (2 * 3 ^ w + D) / 2 = 2 * 3 ^ w + (D / 2 - 3 ^ w) := by
    generalize 3 ^ w = P at hb ⊢; omega
  rw [e]; exact h

theorem esc_S_hT {w D : Nat} (hw : 2 ≤ w) (hD : D % 4 = 0)
    (h : Esc (2 * 3 ^ (w - 1) + D / 2) (w - 1)) : Esc (2 * 3 ^ w + D) w := by
  have e3 : 3 ^ w = 3 * 3 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  rw [e3]
  refine Esc.half (by generalize 3 ^ (w - 1) = P; omega) ?_
  have hP : 1 ≤ 3 ^ (w - 1) := Nat.one_le_pow _ _ (by norm_num)
  refine Esc.tri (by omega) (by generalize 3 ^ (w - 1) = P at hP ⊢; omega) ?_
  have e : (2 * (3 * 3 ^ (w - 1)) + D) / 2 - 3 ^ (w - 1) = 2 * 3 ^ (w - 1) + D / 2 := by
    generalize 3 ^ (w - 1) = P; omega
  rw [e]; exact h

/-- **Lemma F.** -/
theorem esc_lemmaF : ∀ a, 1 ≤ a → ∀ w t, a ≤ w → t % 2 = 1 → t < 3 ^ (w - a + 1) →
    Esc (2 * 3 ^ w + 2 ^ a * t) w := by
  intro a ha
  induction a, ha using Nat.le_induction with
  | base =>
    intro w t hw ht hlt
    have e : w - 1 + 1 = w := by omega
    rw [e] at hlt
    rw [Nat.pow_one]
    refine esc_S_half_small hw (by omega) ?_
    rw [Nat.mul_div_cancel_left t (by norm_num : 0 < 2)]; exact hlt
  | succ a ha ih =>
    intro w t hw ht hlt
    have e2 : 2 ^ (a + 1) * t = 2 * (2 ^ a * t) := by rw [Nat.pow_succ]; ring
    have e4 : 2 ^ (a + 1) * t = 4 * (2 ^ (a - 1) * t) := by
      rw [show a + 1 = (a - 1) + 2 by omega, Nat.pow_add]; ring
    have h4 : 2 ^ (a + 1) * t % 4 = 0 := by rw [e4]; exact Nat.mul_mod_right 4 _
    refine esc_S_hT (by omega) h4 ?_
    rw [e2, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    refine ih (w - 1) t (by omega) ht ?_
    have e : w - 1 - a + 1 = w - (a + 1) + 1 := by omega
    rw [e]; exact hlt

/-- **Endpoint form**: for `q = 3^j + 2^a·t` (`t` odd, `1 ≤ a ≤ j`, `t < 3^(j−a+1)`) the endpoint `(0, 1)` class
`−(q + 3^j)/3^j` of the trap value `λ = q/3^j` escapes. -/
theorem tower_lemmaF {j a t : Nat} (ha : 1 ≤ a) (haj : a ≤ j) (ht : t % 2 = 1) (hlt : t < 3 ^ (j - a + 1)) :
    Esc ((3 ^ j + 2 ^ a * t) + 3 ^ j) j := by
  have e : 3 ^ j + 2 ^ a * t + 3 ^ j = 2 * 3 ^ j + 2 ^ a * t := by ring
  rw [e]; exact esc_lemmaF a ha j t haj ht hlt

/-- Control: `λ = 113/81` (`a = 5 > j = 4`) is outside Lemma F; `λ = 97/81 = 1 + 2^4/81` is inside. -/
example : Esc (97 + 81) 4 := by
  have := tower_lemmaF (j := 4) (a := 4) (t := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa using this

/-- **Companion obstruction instance** (§1783): for the companion `q'_j = 3^j + 2^(m−1)`, the endpoint `(i, b')` class is
`−((3^i + b')·3^(j−i) + 2^(m−1))/3^(j−i)`; if `(3^i + b')·3^(j−i−1) < 2^(m−1)` (i.e. `b'/3^i < 3ε/2 − 1`) no walk from it
escapes, and every walk has ratio `≥ 1/(3^i + b')` (`tower_ratio`). -/
theorem companion_no_escape {i j b m N w t h : Nat} (hm : 2 ≤ m)
    (hsmall : (3 ^ i + b) * 3 ^ (j - i - 1) < 2 ^ (m - 1))
    (hr : RW ((3 ^ i + b) * 3 ^ (j - i) + 2 ^ (m - 1)) (j - i) N w t h) (hw : 1 ≤ w) : 3 ^ (w - 1) < N := by
  have : 1 ≤ 3 ^ i := Nat.one_le_pow _ _ (by norm_num)
  exact tower_no_escape (by omega) (by omega) hsmall hr hw

#print axioms companion_no_escape
#print axioms esc_S_hT
#print axioms esc_lemmaF
#print axioms tower_lemmaF

end RelaxedCollatz.Hole35Light
