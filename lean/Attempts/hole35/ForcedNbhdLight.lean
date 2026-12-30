import Attempts.hole35.TrivialLoopLight

/-!
# Track `hole35`, round 481 (ledger A1005): the split of A1004 — near-tie cycles never meet the trivial loop; the forced
# neighbourhood of `2^s` is a path, not a loop

Paper: notes §2093–§2096.
* `min_scale_member_gt` : at the minimal scale (`2^(s−1)·D < B_k`) every element `y` of a cycle through `2^s` has
  `y > 2^(s−1)`; for `s ≥ 2` the cycle never meets 1 or 2 (ruled-out case: the trivial-loop reduction of A1004 never applies).
* `min_scale_first_triple` : at the minimal scale the first move from `2^s` is a tripling (`RR (3·2^s − 1) (2^s) (k−1) j`).
With `min_scale_entry` (A988: entry exponent `m ≥ s + 1`, so the last move into `2^s` is the halving from `2^(s+1)`), the
forced neighbourhood is the **path** `2^(s+1) → 2^s → 3·2^s − 1 → 9·2^s − 4` (A981), whose net counts `(2 triplings,
1 halving)` are not a cycle — unlike `1 → 2 → 1` = `(1,1)`.  So no loop removal reduces `(j, k)` (exact obstruction in the
surviving case).
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem min_scale_member_gt {s k j y t₁ h₁ t₂ h₂ : Nat} (r1 : RR (2 ^ s) y t₁ h₁) (r2 : RR y (2 ^ s) t₂ h₂)
    (ht : t₁ + t₂ = k) (hh : h₁ + h₂ = j) (hk : 1 ≤ k) (hjk : 2 ^ j ≤ 3 ^ k)
    (hmin : 2 ^ (s - 1) * (3 ^ k - 2 ^ j) < Bq k) : 2 ^ (s - 1) < y := by
  by_contra hle
  push Not at hle
  have hy0 : 0 < y := by
    rcases Nat.eq_zero_or_pos y with h0 | h0
    · subst h0
      obtain ⟨C, hC, -, -⟩ := path_formula r2
      have : 0 < 2 ^ s * 2 ^ h₂ := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
      (simp at hC) <;> omega
    · exact h0
  have hfl := cycle_member_lower r1 r2 ht hh hk hjk hy0
  have := Nat.mul_le_mul_right (3 ^ k - 2 ^ j) hle
  omega

theorem min_scale_first_triple {s k j : Nat} (hr : RR (2 ^ s) (2 ^ s) k j) (hk : 1 ≤ k) (hs : 1 ≤ s)
    (hjk : 2 ^ j ≤ 3 ^ k) (hmin : 2 ^ (s - 1) * (3 ^ k - 2 ^ j) < Bq k) :
    ∃ t', k = t' + 1 ∧ RR (3 * 2 ^ s - 1) (2 ^ s) t' j := by
  rcases RR_first hr (by omega) with ⟨t', ht, -, r⟩ | ⟨h', hh, -, r⟩
  · exact ⟨t', ht, r⟩
  · exfalso
    have e : 2 ^ s / 2 = 2 ^ (s - 1) := by
      rw [show s = (s - 1) + 1 by omega, Nat.pow_succ]; simp
    rw [e] at r
    have hhalf : RR (2 ^ s) (2 ^ (s - 1)) 0 1 := RR.half (by
      rw [show s = (s - 1) + 1 by omega, Nat.pow_succ]; simp) (by rw [e]; exact RR.refl _)
    have := min_scale_member_gt hhalf r (by omega) (by omega) hk hjk hmin
    omega

#print axioms min_scale_member_gt
#print axioms min_scale_first_triple

end RelaxedCollatz.Hole35Light
