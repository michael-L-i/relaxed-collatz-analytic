import Attempts.hole35.StrictStairLight

/-!
# Track `hole35`, round 463 (ledger A987): relaxed cycles with exactly one even tripling are ordinary 3x − 1 orbits of `3·2^t − 1`

Paper: notes §2045–§2048.  A986 (`no_strict_staircase`): every staircase at `j > k` has an even tripling.  Next case:
exactly one.  `RE x y t h e` is a relaxed path with `t` triplings, `h` halvings, `e` of the triplings applied to even
numbers; `e = 0` is an ordinary (accelerated-free) 3x − 1 path.

* `RE_of_RR` : every relaxed path has some even-tripling count.
* `ord_from_pow` : an ordinary path from `2^a` only visits powers of two `2^i`, `i ≤ max a 1`.
* `split_one` : a path with exactly one even tripling is ordinary ⟶ (even `z`) ⟶ `3z − 1` ⟶ ordinary.
* `one_even_cycle` : **a relaxed cycle through `2^s` with exactly one even tripling has its even tripling at some
  `z = 2^t`, `1 ≤ t ≤ max s 1`, and the rest is an ordinary 3x − 1 path from `3·2^t − 1` to `2^s`.**
So one-even-tripling staircases are exactly ordinary 3x − 1 trajectories `3·2^t − 1 ⇝ 2^s` (`s ≥ t`): (3,2) via `t = 2`
(`11 → 32`), (11,7) via `t = 5` (`95 ⇝ 32`, scale `2^5`).  At `t = 1,3,4,6,…` the orbit enters a nontrivial 3x − 1 cycle
or first hits a power `< 2^t` (computed, `t ≤ 40`, illustration only).
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

inductive RE : Nat → Nat → Nat → Nat → Nat → Prop
  | refl (x : Nat) : RE x x 0 0 0
  | tripO {x y t h e : Nat} : x % 2 = 1 → RE (3 * x - 1) y t h e → RE x y (t + 1) h e
  | tripE {x y t h e : Nat} : 1 ≤ x → x % 2 = 0 → RE (3 * x - 1) y t h e → RE x y (t + 1) h (e + 1)
  | half {x y t h e : Nat} : x % 2 = 0 → RE (x / 2) y t h e → RE x y t (h + 1) e

theorem RE_of_RR {x y t h : Nat} (hr : RR x y t h) : ∃ e, RE x y t h e := by
  induction hr with
  | refl x => exact ⟨0, RE.refl x⟩
  | @trip x y t h hx _ ih =>
    obtain ⟨e, he⟩ := ih
    rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
    · exact ⟨e + 1, RE.tripE hx h0 he⟩
    · exact ⟨e, RE.tripO h1 he⟩
  | half hx _ ih => obtain ⟨e, he⟩ := ih; exact ⟨e, RE.half hx he⟩

theorem RR_of_RE {x y t h e : Nat} (hr : RE x y t h e) : RR x y t h := by
  induction hr with
  | refl x => exact RR.refl x
  | tripO hx _ ih => exact RR.trip (by omega) ih
  | tripE hx _ _ ih => exact RR.trip hx ih
  | half hx _ ih => exact RR.half hx ih

theorem ord_from_pow {x y t h e : Nat} (hr : RE x y t h e) :
    e = 0 → ∀ a, x = 2 ^ a → ∃ i, i ≤ max a 1 ∧ y = 2 ^ i := by
  induction hr with
  | refl x => intro _ a hx; exact ⟨a, le_max_left _ _, hx⟩
  | @tripO x y t h e hx _ ih =>
    intro he a hxa
    have ha : a = 0 := by
      rcases Nat.eq_zero_or_pos a with h0 | hpos
      · exact h0
      · exfalso; rw [hxa, show a = (a - 1) + 1 by omega, Nat.pow_succ] at hx; omega
    subst ha
    have hx1 : x = 1 := by simpa using hxa
    obtain ⟨i, hi, hy⟩ := ih he 1 (by rw [hx1]; norm_num)
    exact ⟨i, by simpa using hi, hy⟩
  | tripE _ _ _ _ => intro he; omega
  | @half x y t h e hx _ ih =>
    intro he a hxa
    have hpos : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with h0 | hpos
      · subst h0; simp at hxa; omega
      · exact hpos
    obtain ⟨i, hi, hy⟩ := ih he (a - 1) (by
      rw [hxa, show a = (a - 1) + 1 by omega, Nat.pow_succ]; simp)
    exact ⟨i, by omega, hy⟩

theorem split_one {x y t h e : Nat} (hr : RE x y t h e) :
    e = 1 → ∃ z t₁ h₁ t₂ h₂, 1 ≤ z ∧ z % 2 = 0 ∧ RE x z t₁ h₁ 0 ∧ RE (3 * z - 1) y t₂ h₂ 0 ∧
      t = t₁ + t₂ + 1 ∧ h = h₁ + h₂ := by
  induction hr with
  | refl x => intro he; omega
  | tripO hx _ ih =>
    intro he
    obtain ⟨z, t₁, h₁, t₂, h₂, hz1, hz2, r1, r2, ht, hh⟩ := ih he
    exact ⟨z, t₁ + 1, h₁, t₂, h₂, hz1, hz2, RE.tripO hx r1, r2, by omega, hh⟩
  | @tripE x y t h e hx hx2 r _ =>
    intro he
    have he0 : e = 0 := by omega
    subst he0
    exact ⟨x, 0, 0, t, h, hx, hx2, RE.refl x, r, by omega, by omega⟩
  | half hx _ ih =>
    intro he
    obtain ⟨z, t₁, h₁, t₂, h₂, hz1, hz2, r1, r2, ht, hh⟩ := ih he
    exact ⟨z, t₁, h₁ + 1, t₂, h₂, hz1, hz2, RE.half hx r1, r2, ht, by omega⟩

/-- **One even tripling**: the cycle is `2^s ⇝ 2^t → 3·2^t − 1 ⇝ 2^s` with ordinary 3x − 1 legs. -/
theorem one_even_cycle {s k j : Nat} (hr : RE (2 ^ s) (2 ^ s) k j 1) :
    ∃ t, 1 ≤ t ∧ t ≤ max s 1 ∧ ∃ t₂ h₂, RE (3 * 2 ^ t - 1) (2 ^ s) t₂ h₂ 0 ∧ t₂ + 1 ≤ k := by
  obtain ⟨z, t₁, h₁, t₂, h₂, hz1, hz2, r1, r2, ht, -⟩ := split_one hr rfl
  obtain ⟨i, hi, hz⟩ := ord_from_pow r1 rfl s rfl
  subst hz
  have hi1 : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; simp at hz2
    · exact hpos
  exact ⟨i, hi1, hi, t₂, h₂, r2, by omega⟩

#print axioms RE_of_RR
#print axioms ord_from_pow
#print axioms split_one
#print axioms one_even_cycle

end RelaxedCollatz.Hole35Light
