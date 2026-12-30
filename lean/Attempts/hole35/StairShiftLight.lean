import Attempts.hole35.ComposeThresholdLight

/-!
# Track `hole35`, round 446 (ledger A970): staircase existence is upward-closed in the scale `s`

Paper: notes §2017–§2020.  A staircase at `(j,k)` with scale `2^s` is a nonincreasing `e`, `|e| = k`, with
`cOf e = 2^s·(3^k − 2^j)` (A932).  Shifting every digit by one doubles `cOf`:

* `stair_shift` : `cOf e = 2^s·D` ⟹ `cOf (e.map (·+1)) = 2^(s+1)·D`, with the shifted list nonincreasing of the same length.
So SHARP-HIT at the base of `(j,k)` is "∃ s" (upward-closed); the A968/A969 obstruction says the witness must be a
high-region cycle that no composition of smaller staircases provides.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem stair_shift {e : List Nat} {s D : Nat} (hp : e.Pairwise (· ≥ ·)) (hc : cOf e = 2 ^ s * D) :
    (e.map (· + 1)).Pairwise (· ≥ ·) ∧ (e.map (· + 1)).length = e.length ∧
      cOf (e.map (· + 1)) = 2 ^ (s + 1) * D := by
  refine ⟨hp.map _ (fun a b h => by omega), by simp, ?_⟩
  rw [cOf_map_add, hc, Nat.pow_succ]; ring

#print axioms stair_shift

end RelaxedCollatz.Hole35Light
