import Attempts.hole35.TowerPow2Light

/-!
# Track `hole35`, round 388 (ledger A912): power-of-two endpoints followed by Lemma F (family PF₂), kernel-checked

Paper: notes §1809–§1812.  For a trap value `λ = q/3^j` with `q = 3^j + 2^a t` (`t` odd), the endpoint `(i, b')` has class
`−p/3^d`, `d = j − i`, `p = q + 3^d b' = 3^d (3^i + b') + 2^a t`.  If the integer part is a power of two,
`3^i + b' = 2^(h+1)`, then `p = 2^h (2·3^d + 2^e t)` with `e = a − h`: `h` halvings reach a Lemma-F state.

* `esc_halve` : `Esc N d → Esc (2^h · N) d`.
* `esc_PF2`   : `1 ≤ e ≤ d`, `t` odd, `t < 3^(d−e+1)` ⟹ `Esc (2^h · (2·3^d + 2^e t)) d`.
* `tower_PF2` : endpoint form — `3^i + b' = 2^(h+1)` ⟹ the class of `q = 3^(i+d) + 2^(h+e) t` at `(i, b')` escapes.
  Lemma F at `(0, 1)` is the case `i = h = 0`.  PF₂ certifies a stationary 90.17% of the non-tower trap values at every
  height `j ≤ 12` and never the tower value.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem esc_halve : ∀ h, ∀ {N d : Nat}, Esc N d → Esc (2 ^ h * N) d := by
  intro h
  induction h with
  | zero => intro N d hN; simpa using hN
  | succ h ih =>
    intro N d hN
    have e : 2 ^ (h + 1) * N = 2 * (2 ^ h * N) := by rw [Nat.pow_succ]; ring
    rw [e]
    refine Esc.half (Nat.mul_mod_right 2 _) ?_
    rw [Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    exact ih hN

theorem esc_PF2 {h d e t : Nat} (he : 1 ≤ e) (hed : e ≤ d) (ht : t % 2 = 1) (hlt : t < 3 ^ (d - e + 1)) :
    Esc (2 ^ h * (2 * 3 ^ d + 2 ^ e * t)) d :=
  esc_halve h (esc_lemmaF e he d t hed ht hlt)

/-- **Endpoint form of PF₂.** -/
theorem tower_PF2 {i d h e t b : Nat} (hb : 3 ^ i + b = 2 ^ (h + 1)) (he : 1 ≤ e) (hed : e ≤ d)
    (ht : t % 2 = 1) (hlt : t < 3 ^ (d - e + 1)) :
    Esc ((3 ^ (i + d) + 2 ^ (h + e) * t) + 3 ^ d * b) d := by
  have key : (3 ^ (i + d) + 2 ^ (h + e) * t) + 3 ^ d * b = 2 ^ h * (2 * 3 ^ d + 2 ^ e * t) := by
    have e1 : 3 ^ (i + d) + 3 ^ d * b = 3 ^ d * (3 ^ i + b) := by rw [Nat.pow_add]; ring
    have e2 : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [Nat.pow_succ]; ring
    calc (3 ^ (i + d) + 2 ^ (h + e) * t) + 3 ^ d * b
        = (3 ^ (i + d) + 3 ^ d * b) + 2 ^ (h + e) * t := by ring
      _ = 3 ^ d * (2 * 2 ^ h) + 2 ^ h * 2 ^ e * t := by rw [e1, hb, e2, Nat.pow_add]
      _ = 2 ^ h * (2 * 3 ^ d + 2 ^ e * t) := by ring
  rw [key]
  exact esc_PF2 he hed ht hlt

/-- Control: `j = 3`, `q = 43 = 27 + 2^4·1` (`a = 4 > j`, outside Lemma F at `(0,1)`) is certified at `(i, b') = (1, 5)`:
`3 + 5 = 8 = 2^3` (`h = 2`, `e = 2`, `d = 2`, `t = 1 < 3^1`). -/
example : Esc ((3 ^ (1 + 2) + 2 ^ (2 + 2) * 1) + 3 ^ 2 * 5) 2 :=
  tower_PF2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

#print axioms esc_halve
#print axioms esc_PF2
#print axioms tower_PF2

end RelaxedCollatz.Hole35Light
