import Attempts.hole35.TowerRenormLight

/-!
# Track `hole35`, round 382 (ledger A906): pure-halving escape at deep endpoints (Lemma P), kernel-checked

Paper: notes §1785–§1788.  A rational class `−2^s·u/3^d` with `u ≤ 3^(d−1)` escapes by `s` halvings (`esc_pow2`).
At the deepest rational endpoint `i = j − 1` (`d = 1`) of a trap value `λ = q/3^j`, the class is `−(q + 3b')/3`; choosing
`q + 3b' = 2^s` gives an escape.

* `companion_P`: companion `q'_j = 3^j + 2^(m−1)`, `b' = 2^(m−1) − 3^(j−1)`: class `−2^(m+1)/3` escapes.  This `b'` is
  admissible for every `r' > 2λ'` (paper), so **no companion is an all-walk trap**.
* `tower_P`: tower `q_j = 3^j + 2^m`, `b' = 2^m − 3^(j−1)`: class `−2^(m+2)/3` escapes; admissible iff `r' ≥ 6ε − 2`, so
  **Theorem T's upper end `6ε_j − 2` is sharp for every `j`**.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

/-- **Lemma P.** `x = −2^s·u/3^d` with `u ≤ 3^(d−1)`, `d ≥ 1`, escapes by halving. -/
theorem esc_pow2 : ∀ s, ∀ {u d : Nat}, 1 ≤ d → u ≤ 3 ^ (d - 1) → Esc (2 ^ s * u) d := by
  intro s
  induction s with
  | zero => intro u d hd hu; simpa using Esc.stop hd hu
  | succ s ih =>
    intro u d hd hu
    have e : 2 ^ (s + 1) * u = 2 * (2 ^ s * u) := by rw [Nat.pow_succ]; ring
    rw [e]
    refine Esc.half (Nat.mul_mod_right 2 _) ?_
    rw [Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    exact ih hd hu

/-- Companion `q'_j = 3^j + 2^(m−1)`: the endpoint `(j − 1, 2^(m−1) − 3^(j−1))` class `−2^(m+1)/3` escapes. -/
theorem companion_P {j m : Nat} (hj : 1 ≤ j) (hm1 : 1 ≤ m) (hm : 3 ^ (j - 1) < 2 ^ (m - 1)) :
    Esc ((3 ^ j + 2 ^ (m - 1)) + 3 * (2 ^ (m - 1) - 3 ^ (j - 1))) 1 := by
  have e3 : 3 ^ j = 3 * 3 ^ (j - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have e2 : 2 ^ (m + 1) = 4 * 2 ^ (m - 1) := by
    rw [show m + 1 = (m - 1) + 2 by omega, Nat.pow_add]; ring
  have e : (3 ^ j + 2 ^ (m - 1)) + 3 * (2 ^ (m - 1) - 3 ^ (j - 1)) = 2 ^ (m + 1) * 1 := by
    rw [e3, Nat.mul_one, e2]
    generalize 3 ^ (j - 1) = P at hm ⊢
    generalize 2 ^ (m - 1) = W at hm ⊢
    omega
  rw [e]; exact esc_pow2 (m + 1) (le_refl 1) (by simp)

/-- Tower `q_j = 3^j + 2^m`: the endpoint `(j − 1, 2^m − 3^(j−1))` class `−2^(m+2)/3` escapes. -/
theorem tower_P {j m : Nat} (hj : 1 ≤ j) (hm : 3 ^ (j - 1) < 2 ^ m) :
    Esc ((3 ^ j + 2 ^ m) + 3 * (2 ^ m - 3 ^ (j - 1))) 1 := by
  have e3 : 3 ^ j = 3 * 3 ^ (j - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have e2 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [Nat.pow_add]; ring
  have e : (3 ^ j + 2 ^ m) + 3 * (2 ^ m - 3 ^ (j - 1)) = 2 ^ (m + 2) * 1 := by
    rw [e3, Nat.mul_one, e2]
    generalize 3 ^ (j - 1) = P at hm ⊢
    generalize 2 ^ m = W at hm ⊢
    omega
  rw [e]; exact esc_pow2 (m + 2) (le_refl 1) (by simp)

/-- Control: companion `q'_7 = 4235` (`m = 12`), `b' = 2048 − 729 = 1319`: `4235 + 3·1319 = 8192 = 2^13`. -/
example : Esc (4235 + 3 * 1319) 1 := by
  have := companion_P (j := 7) (m := 12) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this ⊢; exact this

#print axioms esc_pow2
#print axioms companion_P
#print axioms tower_P

end RelaxedCollatz.Hole35Light
