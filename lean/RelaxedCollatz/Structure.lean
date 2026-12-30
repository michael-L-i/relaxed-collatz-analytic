import RelaxedCollatz.Saturation23

/-!
# Structure of the reachable set

Forced last moves, forward closure of the unreachable set, and the first
congruence facts about a least unreachable number.
-/

namespace RelaxedCollatz

/-- An odd reachable number has `3n + 1` reachable (its last move is forced). -/
theorem Reach.triple_of_odd {n : ℕ} (h : Reach n) (hodd : n % 2 = 1) : Reach (3 * n + 1) := by
  cases h with
  | one => exact reach_two_pow 2
  | double _ => omega
  | third _ h' => exact h'

/-- An even reachable number comes from its half or from `3n + 1`. -/
theorem Reach.half_or_triple {n : ℕ} (h : Reach n) (heven : n % 2 = 0) :
    Reach (n / 2) ∨ Reach (3 * n + 1) := by
  cases h with
  | one => omega
  | @double x hx => left; rwa [Nat.mul_div_cancel_left x (by norm_num)]
  | third _ h' => right; exact h'

/-- For odd positive `n`: `n` is reachable iff `3n + 1` is. -/
theorem reach_odd_iff {n : ℕ} (hn : 0 < n) (hodd : n % 2 = 1) :
    Reach n ↔ Reach (3 * n + 1) :=
  ⟨fun h => h.triple_of_odd hodd, fun h => Reach.third hn h⟩

/-- A least unreachable number is `3 mod 4`: every other positive number is
reachable as soon as all smaller positive numbers are. -/
theorem reach_of_smaller {n : ℕ} (hn : 0 < n) (hmod : n % 4 ≠ 3)
    (hs : ∀ m : ℕ, 0 < m → m < n → Reach m) : Reach n := by
  rcases (by omega : n % 2 = 0 ∨ n % 4 = 1) with h | h
  · exact Reach.of_half h (hs (n / 2) (by omega) (by omega))
  · by_cases h1 : n = 1
    · subst h1; exact Reach.one
    · refine Reach.third hn (Reach.of_half (by omega) (Reach.of_half (by omega) ?_))
      exact hs ((3 * n + 1) / 2 / 2) (by omega) (by omega)

/-- If coverage fails, the least unreachable number is `3 mod 4`. -/
theorem least_unreachable_mod_four (h : ¬ RelaxedCoverage) :
    ∃ n : ℕ, 0 < n ∧ ¬ Reach n ∧ n % 4 = 3 ∧ ∀ m : ℕ, 0 < m → m < n → Reach m := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ ¬ Reach n := by
    by_contra hne
    exact h (fun n hn => by_contra fun hr => hne ⟨n, hn, hr⟩)
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_, ?_⟩
  · by_contra hmod
    exact (Nat.find_spec hex).2 (reach_of_smaller (Nat.find_spec hex).1 hmod
      (fun m hm hlt => by_contra fun hr => Nat.find_min hex hlt ⟨hm, hr⟩))
  · intro m hm hlt
    by_contra hr
    exact Nat.find_min hex hlt ⟨hm, hr⟩

end RelaxedCollatz
