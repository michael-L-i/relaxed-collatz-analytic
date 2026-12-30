import Attempts.hole35.TowerA2Light

/-!
# Track `hole35`, round 390 (ledger A914): the `v₂ = 5` recursion in the window `(−5/2, −2)`

Paper: notes §1817–§1820.  A window state is `x = −2 − s/3^d` (`N = 2·3^d + s`, `s` even, `2s < 3^d`).  For `v₂(s) ≤ 4`
Lemma F applies (`small_v2_bound`).  For `s = 32u` (`u` odd) four forced `hT` steps and one big half map the state to
`N' = 2·3^(d−4) + (u − 3^(d−4))` at level `d − 4` — again a window state, since `u/3^(d−4) − 1 < (3/2)^4/4 − 1 < 1/2`.

* `window_a5` : `5 ≤ d`, `u` odd, `3^(d−4) < u`, and the level-`(d−4)` state escapes ⟹ `Esc (2·3^d + 32u) d`.
  (If `u < 3^(d−4)` Lemma F applies directly; `u = 3^(d−4)` lands on `x = −2`, the `−2 ↔ −1` cycle.)
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem window_a5 {d u : Nat} (hd : 5 ≤ d) (hu : u % 2 = 1) (hbig : 3 ^ (d - 4) < u)
    (h : Esc (2 * 3 ^ (d - 4) + (u - 3 ^ (d - 4))) (d - 4)) : Esc (2 * 3 ^ d + 32 * u) d := by
  -- step 1: (d, 32u) → (d−1, 16u)
  refine esc_S_hT (by omega) (by omega) ?_
  rw [show 32 * u / 2 = 16 * u by omega]
  -- step 2: (d−1, 16u) → (d−2, 8u)
  refine esc_S_hT (by omega) (by omega) ?_
  rw [show 16 * u / 2 = 8 * u by omega, show d - 1 - 1 = d - 2 by omega]
  -- step 3: (d−2, 8u) → (d−3, 4u)
  refine esc_S_hT (by omega) (by omega) ?_
  rw [show 8 * u / 2 = 4 * u by omega, show d - 2 - 1 = d - 3 by omega]
  -- step 4: (d−3, 4u) → (d−4, 2u)
  refine esc_S_hT (by omega) (by omega) ?_
  rw [show 4 * u / 2 = 2 * u by omega, show d - 3 - 1 = d - 4 by omega]
  -- big half: (d−4, 2u) → (d−4, u − 3^(d−4))
  refine esc_S_half_big (by omega) (by rw [show 2 * u / 2 = u by omega]; exact hbig) ?_
  rw [show 2 * u / 2 = u by omega]
  exact h

#print axioms window_a5

end RelaxedCollatz.Hole35Light
