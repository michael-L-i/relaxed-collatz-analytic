import Attempts.hole35.ForcedNbhdLight

/-!
# Track `hole35`, round 482 (ledger A1006): no sub-loops at best approximants — loop removal never applies

Paper: notes §2097–§2100.  A1005: the forced neighbourhood of `2^s` is an open path, so the trivial-loop reduction
fails there.  General form, for every point of every cycle:

* `subcycle_lower` : a relaxed cycle `RR z z t h` with `t ≥ 1`, `z > 0` is lower-type: `2^h < 3^t`.
* `no_subloop` : at a best lower approximant `(j, k)` no value `z` carries two cycles `RR z z (k₁, j₁)`, `RR z z (k₂, j₂)`
  with `k₁, k₂ ≥ 1`, `k₁ + k₂ = k`, `j₁ + j₂ = j`.  Hence **every relaxed cycle at a best approximant is simple (visits no
  value twice), and no loop can be removed anywhere** — the trivial-loop mechanism of A1004 (which needs the sub-loop
  `1 → 2 → 1`) has no analogue at best approximants.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem subcycle_lower {z t h : Nat} (hr : RR z z t h) (ht : 1 ≤ t) (hz : 0 < z) : 2 ^ h < 3 ^ t :=
  min_prefix hr le_rfl ht hz

theorem no_subloop {j k z k₁ j₁ k₂ j₂ : Nat}
    (hbest : ∀ b' h, 1 ≤ b' → b' < k → 2 ^ h < 3 ^ b' → 3 ^ k * 2 ^ h ≤ 3 ^ b' * 2 ^ j)
    (hz : 0 < z) (r1 : RR z z k₁ j₁) (r2 : RR z z k₂ j₂) (hk1 : 1 ≤ k₁) (hk2 : 1 ≤ k₂)
    (hk : k₁ + k₂ = k) (hj : j₁ + j₂ = j) : False :=
  ballot_unique hbest hk hj hk1 (by omega) (subcycle_lower r1 hk1 hz) (subcycle_lower r2 hk2 hz)

#print axioms subcycle_lower
#print axioms no_subloop

end RelaxedCollatz.Hole35Light
