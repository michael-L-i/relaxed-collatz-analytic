import Attempts.hole35.OddWindowLight

/-!
# Track `hole35`, round 394 (ledger A918): the PEF family — endpoint integer part `2^a` and re-decomposition

Paper: notes §1833–§1836.  For a trap value `q = 3^j + 2^a t` (`t` odd) choose the endpoint `(i, b')` with
`3^i + b' = 2^a` (natural choice `i = ⌊a log₃ 2⌋`).  Then `p = q + 3^d b' = 2^a (3^d + t)` (`d = j − i`): `a` halvings
reach `3^d + t`, which is a Lemma-E state if `t < 3^d` and the Lemma-F state `2·3^d + (t − 3^d)` if `t > 3^d`
(re-decomposition: the remainder is `t − 3^d`, not `t`).  `a2band_cert` (A913) is the case `a = 2`, `i = 1`.

* `tower_PEF_E` : `3^i + b = 2^a`, `t` odd, `t < 3^d`, `1 ≤ d` ⟹ the class of `q = 3^(i+d) + 2^a t` at `(i, b)` escapes.
* `tower_PEF_F` : `3^i + b = 2^a`, `t = 3^d + 2^e τ` with Lemma-F conditions ⟹ escape.
PF₂ ∪ PEF certify a stationary ≈ 99.78% of the non-tower trap values (`j = 9 … 14`), never the tower value.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem pef_identity {i d a b t : Nat} (hb : 3 ^ i + b = 2 ^ a) :
    (3 ^ (i + d) + 2 ^ a * t) + 3 ^ d * b = 2 ^ a * (3 ^ d + t) := by
  have e1 : 3 ^ (i + d) + 3 ^ d * b = 3 ^ d * (3 ^ i + b) := by rw [Nat.pow_add]; ring
  calc (3 ^ (i + d) + 2 ^ a * t) + 3 ^ d * b = (3 ^ (i + d) + 3 ^ d * b) + 2 ^ a * t := by ring
    _ = 3 ^ d * 2 ^ a + 2 ^ a * t := by rw [e1, hb]
    _ = 2 ^ a * (3 ^ d + t) := by ring

theorem tower_PEF_E {i d a b t : Nat} (hb : 3 ^ i + b = 2 ^ a) (hd : 1 ≤ d) (ht : t % 2 = 1) (hlt : t < 3 ^ d) :
    Esc ((3 ^ (i + d) + 2 ^ a * t) + 3 ^ d * b) d := by
  rw [pef_identity hb]
  refine esc_halve a ?_
  have hodd : 3 ^ d % 2 = 1 := Nat.pow_mod 3 d 2 ▸ (by simp)
  refine esc_even_window (3 ^ d - t) hd (by omega) ?_ ?_
  · generalize 3 ^ d = P at hodd hlt ⊢; omega
  · generalize 3 ^ d = P at hodd hlt ⊢; omega

theorem tower_PEF_F {i d a b e τ : Nat} (hb : 3 ^ i + b = 2 ^ a) (he : 1 ≤ e) (hed : e ≤ d) (hτ : τ % 2 = 1)
    (hlt : τ < 3 ^ (d - e + 1)) :
    Esc ((3 ^ (i + d) + 2 ^ a * (3 ^ d + 2 ^ e * τ)) + 3 ^ d * b) d := by
  rw [pef_identity hb]
  refine esc_halve a ?_
  have : 3 ^ d + (3 ^ d + 2 ^ e * τ) = 2 * 3 ^ d + 2 ^ e * τ := by ring
  rw [this]
  exact esc_lemmaF e he d τ hed hτ hlt

/-- Control (`a = 4`, `i = 2`, `b' = 7`): `j = 6`, `t = 3^4 + 2 = 83`, `q = 729 + 16·83 = 2057`. -/
example : Esc ((3 ^ (2 + 4) + 2 ^ 4 * (3 ^ 4 + 2 ^ 1 * 1)) + 3 ^ 4 * 7) 4 :=
  tower_PEF_F (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

#print axioms tower_PEF_E
#print axioms tower_PEF_F

end RelaxedCollatz.Hole35Light
