import Attempts.hole35.NoCompositeLight

/-!
# Track `hole35`, round 484 (ledger A1008): the doubling lemma for core multiples — `2p` inherits a staircase at the same scale

Paper: notes §2105–§2108.  A1007 closed every reduction at best approximants; the core also contains multiples `m·p`.

* `pow_le_cOf` : every digit `x ∈ e` has `2^x ≤ cOf e`.
* `stair_double` : a staircase `cOf e = 2^s·(3^k − 2^j)` (`|e| = k`, nonincreasing) with `cOf e < 2^(j+1)` gives a staircase
  `e.map (· + j) ++ e` at `(2j, 2k)` with the **same** scale `2^s`.
Paper: `D(2p) = D(p)(3^k + 2^j)`, `B_(2k) = B_k(3^k + 1)`, so `s_min(2p) = s_min(p)` ⟺ `X(p)(3^k + 1) < 2^(s−1) D (D + 2)` (a
bottom band for `X(p)`, relative width ≈ `(r − 1)/2`); in that case MinScale(p) ⟹ MinScale(2p).  Otherwise the scale drops and
the `2p` point is not a `p + p` composite (factor scale below `p`'s floor) — the surviving, primitive case.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem pow_le_cOf : ∀ (e : List Nat) (x : Nat), x ∈ e → 2 ^ x ≤ cOf e := by
  intro e
  induction e with
  | nil => intro x hx; simp at hx
  | cons h t ih =>
    intro x hx
    have hc : cOf (h :: t) = 3 * cOf t + 2 ^ h := rfl
    rcases List.mem_cons.mp hx with rfl | hx'
    · omega
    · have := ih x hx'; have := Nat.two_pow_pos h; omega

theorem stair_double {e : List Nat} {s j k : Nat} (hp : e.Pairwise (· ≥ ·)) (hl : e.length = k)
    (hjk : 2 ^ j ≤ 3 ^ k) (hc : cOf e = 2 ^ s * (3 ^ k - 2 ^ j)) (hsmall : cOf e < 2 ^ (j + 1)) :
    (e.map (· + j) ++ e).Pairwise (· ≥ ·) ∧ (e.map (· + j) ++ e).length = k + k ∧
      cOf (e.map (· + j) ++ e) = 2 ^ s * (3 ^ (k + k) - 2 ^ (j + j)) := by
  have hdig : ∀ y ∈ e, y ≤ j := by
    intro y hy
    have h1 := pow_le_cOf e y hy
    by_contra hc'
    have : 2 ^ (j + 1) ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have := stair_compose (s₁ := s) (s₂ := s) hp hl hc hp hl hc hjk hjk (by omega)
    (fun x _ y hy => by have := hdig y hy; omega)
  simpa [show j + s - s = j by omega] using this

#print axioms pow_le_cOf
#print axioms stair_double

end RelaxedCollatz.Hole35Light
