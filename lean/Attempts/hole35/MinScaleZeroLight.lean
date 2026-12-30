import Attempts.hole35.MinScaleLight

/-!
# Track `hole35`, round 457 (ledger A981): at the minimal scale a staircase contains a 0 digit

Paper: notes §2033–§2036.  If every digit of a staircase `cOf e = 2^s·D` (`|e| = k`) is `≥ 1`, then `e = e'.map (·+1)`
with `cOf e' = 2^(s−1)·D`, and `stair_scale_lower` gives `B_k ≤ 2^(s−1)·D`.

* `min_scale_has_zero` : if `2^(s−1)·D < B_k` (minimal scale) and `cOf e = 2^s·D`, `|e| = k`, then `0 ∈ e`.
In relaxed-game terms (A975): every minimal-scale cycle starts at `2^s` with an immediate tripling `2^s → 3·2^s − 1`, so
MinScale′ (A980) is a statement about relaxed 3x − 1 paths from `3·2^(s_min) − 1` back to `2^(s_min)`.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem min_scale_has_zero {e : List Nat} {s D : Nat} (hs : 1 ≤ s) (hmin : 2 ^ (s - 1) * D < Bq e.length)
    (hc : cOf e = 2 ^ s * D) : 0 ∈ e := by
  by_contra h0
  have hpos : ∀ x ∈ e, 1 ≤ x := fun x hx => Nat.one_le_iff_ne_zero.mpr (fun h => h0 (h ▸ hx))
  -- e = e'.map (· + 1) with e' = e.map (· − 1)
  set e' := e.map (· - 1) with he'
  have hmap : e'.map (· + 1) = e := by
    rw [he', List.map_map]
    conv_rhs => rw [← List.map_id e]
    apply List.map_congr_left
    intro x hx; have := hpos x hx; simp; omega
  have hc' : cOf e' = 2 ^ (s - 1) * D := by
    have h1 := cOf_map_add 1 e'
    rw [hmap, hc, pow_one] at h1
    have e2 : 2 ^ s = 2 * 2 ^ (s - 1) := by rw [← Nat.pow_succ']; congr 1; omega
    rw [e2, mul_assoc] at h1
    omega
  have hlow := stair_scale_lower hc'
  rw [he', List.length_map] at hlow
  omega

#print axioms min_scale_has_zero

end RelaxedCollatz.Hole35Light
