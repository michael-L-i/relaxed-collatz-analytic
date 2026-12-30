import Attempts.hole35.LegsEntryLight

/-!
# Track `hole35`, round 465 (ledger A989): cycle elements avoid multiples of 3; the member floor is sharp

Paper: notes §2053–§2056.
* `end_not_three` : the endpoint of a relaxed path with `≥ 1` tripling is not divisible by 3.
* `cycle_not_three` : no element of a relaxed cycle (`k ≥ 1`) is divisible by 3.
Census (k = 12, no extension): at `(19,12)` every non-multiple of 3 in `[⌈B₁₂/D⌉, 2^6) = [38, 64)` carries a relaxed cycle,
so `cycle_member_lower` + `cycle_not_three` is sharp there — and none of those cycles meets `2^6`.  Hence "2^(s_min) is
the minimum of every cycle through it" (MinCycle, computed for all approximants k ≤ 9 and near-ties k ≤ 12) does **not**
follow from any bound valid for all cycles at `(j, k)`: it is a property of the cycles through the power of two.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem end_not_three {x : Nat} : ∀ (h y t : Nat), RR x y t h → 1 ≤ t → ¬ 3 ∣ y := by
  intro h
  induction h with
  | zero =>
    intro y t hr ht
    rcases RR_last hr (by omega) with ⟨w, t', -, hw, hy, -⟩ | ⟨w, h', hh, -, -, -⟩
    · omega
    · omega
  | succ h ih =>
    intro y t hr ht
    rcases RR_last hr (by omega) with ⟨w, t', -, hw, hy, -⟩ | ⟨w, h', hh, hw, hy, r'⟩
    · omega
    · have hh' : h' = h := by omega
      subst hh'
      have := ih w t r' ht
      omega

theorem cycle_not_three {q k j : Nat} (hr : RR q q k j) (hk : 1 ≤ k) : ¬ 3 ∣ q :=
  end_not_three j q k hr hk

#print axioms end_not_three
#print axioms cycle_not_three

end RelaxedCollatz.Hole35Light
