import Attempts.hole35.DoublingLight

/-!
# Track `hole35`, round 485 (ledger A1009): `(76, 48)` is a composite — correction to A984's core

Paper: notes §2109–§2112.  For a best approximant `p` let `u*` be the largest upper-type ratio `3^b/2^a < 1` with
`0 < b < k_p`.  A factor of `m·p` is `i·p + (a, b)` (`0 ≤ b < k_p`); the remainders satisfy `b₁ + b₂ ∈ {0, k_p}`, and
bestness of `p` forces either both factors to be multiples of `p`, or one twisted by an upper ratio `u > r_p^(−(m−1))`.
So for `(m − 1)·log r_p < log(1/u*)` the only splits are `i·p + (m − i)·p`, and `m·p` is composite iff some smaller multiple
has `s_min ≤ s_min(m·p)` (tail floor).  For `p = (19,12)` (`u* = 243/256`): `m ≤ 4`; `s_min = 6, 5, 4, 4` for `1p … 4p`, so
`2p = (38,24)` and `3p = (57,36)` are primitive, but **`4p = (76,48) = (19,12) + (57,36)`** at its minimal scale `2^4`:

* `comp_76_48` : the `(19,12)` seed shifted by `55` followed by the `(57,36)` seed is a staircase at `(76,48)`, scale `2^4`.
A984's closure labelled `(76,48)` a "Lean seed" before testing this split; its core claim is corrected.  (`m = 5`: the
twisted split appears, `(95,60) = (84,53) + (11,7)` with `(84,53) = 4p + (8,5)`, as predicted by `m − 1 ≥ 3.85`.)
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem comp_76_48 :
    cOf ([14, 12, 12, 9, 8, 3, 3, 2, 2, 2, 0, 0].map (· + (57 + 4 - 6)) ++
      [36,33,28,28,28,28,27,25,25,25,23,23,23,20,19,19,19,18,17,15,15,13,12,12,12,10,10,8,6,4,3,2,1,1,0,0])
      = 2 ^ 4 * (3 ^ (12 + 36) - 2 ^ (19 + 57)) :=
  (stair_compose (s₁ := 6) (s₂ := 4) (by decide) rfl stair_19_12 (by decide) rfl stair_57_36
    (by norm_num) (by norm_num) (by norm_num) (by decide)).2.2

#print axioms comp_76_48

end RelaxedCollatz.Hole35Light
