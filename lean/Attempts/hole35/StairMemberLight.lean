import Attempts.hole35.StairComposeLight
import Attempts.hole35.CellLight

/-!
# Track `hole35`, round 408 (ledger A932): a staircase is exactly a membership certificate — CST is hole-avoidance

Paper: notes §1889–§1892.  A staircase for `(j, k, s)` is a nonincreasing `e` of length `k` with
`cOf e = 2^s (3^k − 2^j)`.  Put `X = 2^s (3^k − 2^j) − B_k` (so `X + B_k = 2^s(3^k − 2^j)`).

* `staircase_iff_member` : if `X < B_(k+1)`, then a staircase exists **iff** `X ∈ A` (`truncate` gives exactly `k`
  digits; conversely `cOf_eq`).
* `minimal_s_small` : for the minimal `s` (`2^(s−1)(3^k − 2^j) < B_k`), `X < B_(k+1)` holds automatically.
Hence **CST(j, k) ⟺ X_(s_min) ∉ Ḡ**, and `X = ((2^(s+1) − 1)·3^k + 1 − 2^(s+j+1))/2` is an UP half-gap with Mersenne
coefficient `2^(s+1) − 1`.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem staircase_iff_member {k X T : Nat} (hX : X + Bq k = T) (hsize : X < Bq (k + 1)) :
    (∃ e : List Nat, e.Pairwise (· ≥ ·) ∧ e.length = k ∧ cOf e = T) ↔ ∃ c, InA c X := by
  constructor
  · rintro ⟨e, hp, hl, hc⟩
    refine ⟨cOf e, e, hp, fun x hx => le_cOf e x hx, ?_⟩
    have h1 := cOf_eq e
    rw [hl] at h1
    omega
  · rintro ⟨c, hA⟩
    obtain ⟨l, hl, hp, -, hm⟩ := truncate hA hsize
    refine ⟨l, hp, hl, ?_⟩
    have h1 := cOf_eq l
    rw [hl] at h1
    omega

theorem minimal_s_small {k X T : Nat} (hk : 1 ≤ k) (hX : X + Bq k = T) (hmin : T < 2 * Bq k + 2) :
    X < Bq (k + 1) := by
  have h1 : Bq (k + 1) = 3 * Bq k + 1 := rfl
  have h2 := two_Bq k
  have h3 : 3 ≤ 3 ^ k := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  omega

/-- Control: the `(19, 12)` staircase exists, and `X = 2^6·7153 − B_12 = 192072` is a member. -/
example : ∃ c, InA c 192072 := by
  have h := (staircase_iff_member (k := 12) (X := 192072) (T := 2 ^ 6 * (3 ^ 12 - 2 ^ 19)) (by decide) (by decide)).mp
    ⟨_, by decide, rfl, stair_19_12⟩
  exact h

#print axioms staircase_iff_member
#print axioms minimal_s_small

end RelaxedCollatz.Hole35Light
