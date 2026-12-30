import Attempts.hole35.BallotLight

/-!
# Track `hole35`, round 480 (ledger A1004): the trivial-loop reduction — cycles through 1 are cycles through 2 one level down

Paper: notes §2089–§2092.  Census (k ≤ 12): every MinScale failure has `s_min ≤ 1`; MinScale holds at every approximant
with `s_min ≥ 2` (the near-ties, MinScale′).  At `s_min ≤ 1` the cycle passes through 1 or 2, where the moves are forced:

* `cycle_through_one` : `RR 1 1 k j` with `k + j > 0` ⟺ `1 ≤ k`, `1 ≤ j` and `RR 2 2 (k − 1) (j − 1)`
  (1 is odd, so it must triple to 2; its only predecessor is 2, since `3w − 1 = 1` has no solution).
So MinScale at an `s_min = 0` approximant `(j, k)` is exactly a scale-2 staircase at `(j − 1, k − 1)`: the generic regime
reduces one level at a fixed tiny scale (which may lie below that approximant's floor), unlike the near-tie regime.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem RR_first {x y t h : Nat} (hr : RR x y t h) (hp : 0 < t + h) :
    (∃ t', t = t' + 1 ∧ 1 ≤ x ∧ RR (3 * x - 1) y t' h) ∨ (∃ h', h = h' + 1 ∧ x % 2 = 0 ∧ RR (x / 2) y t h') := by
  cases hr with
  | refl => omega
  | trip hx r => exact Or.inl ⟨_, rfl, hx, r⟩
  | half hx r => exact Or.inr ⟨_, rfl, hx, r⟩

theorem cycle_through_one {k j : Nat} (hkj : 0 < k + j) :
    RR 1 1 k j ↔ (1 ≤ k ∧ 1 ≤ j ∧ RR 2 2 (k - 1) (j - 1)) := by
  constructor
  · intro hr
    rcases RR_first hr hkj with ⟨t, ht, -, r⟩ | ⟨h', -, h2, -⟩
    · have r2 : RR 2 1 t j := by simpa using r
      have hp : 0 < t + j := by
        rcases Nat.eq_zero_or_pos (t + j) with h0 | h0
        · have := RR_zero r2 (by omega) (by omega); omega
        · exact h0
      rcases RR_last r2 hp with ⟨w, t', -, hw, hy, -⟩ | ⟨w, h', hh, hw, hy, r'⟩
      · omega
      · have hw2 : w = 2 := by omega
        subst hw2
        refine ⟨by omega, by omega, ?_⟩
        rw [show k - 1 = t by omega, show j - 1 = h' by omega]; exact r'
    · simp at h2
  · rintro ⟨hk, hj, r⟩
    have hhalf : RR 2 1 0 1 := RR.half (by norm_num) (by simpa using RR.refl 1)
    have h1 := RR_trans r hhalf
    have h2 : RR 1 1 (k - 1 + 0 + 1) (j - 1 + 1) := RR.trip (by norm_num) (by simpa using h1)
    rwa [show k - 1 + 0 + 1 = k by omega, show j - 1 + 1 = j by omega] at h2

#print axioms cycle_through_one

end RelaxedCollatz.Hole35Light
