import Attempts.hole35.TwoUnitLALight

/-!
# Track `hole35`, round 417 (ledger A941): the two single-step branches of LA

Paper: notes §1925–§1928.  For a hole `t` and the LA shift `y = t + 2·3^n`:

* `aligned_branch` : if `t = 2s + B_n` (the hole's own top column equals `n`), then `RB (s + 3^n) n ⟹ RB y n`
  (`y = 2(s + 3^n) + B_n`).  Census: column-aligned in 32/340 LA instances; succeeds 29/32.
* `mirror_branch` : if `4w = t + B_n + 2` (the mirror lift, `ζ_w = (ζ_t + 3^n)/4`; exactly the non-thin class),
  then `RB w n ⟹ RB y n` (`y = 2(2w + B_n) + B_n`).  Census: 294/313; `w` is a hole 19 times (base rate 7.17).
Neither branch is forced: hole-ness enters only through the descent column `c`, and `c < n` in 308/340 instances.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem aligned_branch {t s n : Nat} (hn : 1 ≤ n) (he : t = 2 * s + Bq n) (h : RB (s + 3 ^ n) n) :
    RB (t + 2 * 3 ^ n) n :=
  RB.step hn le_rfl (by omega) h

theorem mirror_branch {t w n : Nat} (hn : 1 ≤ n) (hw : 4 * w = t + Bq n + 2) (h : RB w n) :
    RB (t + 2 * 3 ^ n) n := by
  have hB := two_Bq n
  exact RB.step hn le_rfl (show t + 2 * 3 ^ n = 2 * (2 * w + Bq n) + Bq n by omega)
    (RB.step hn le_rfl rfl h)

#print axioms aligned_branch
#print axioms mirror_branch

end RelaxedCollatz.Hole35Light
