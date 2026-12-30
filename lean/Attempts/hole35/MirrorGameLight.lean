import Attempts.hole35.W5RaiseLight

/-!
# Track `hole35`, round 430 (ledger A954): twisted staircases are mirror-game cycles; the mod-3 condition

Paper: notes §1973–§1976.  In `y_l = u_l / 2^(e_l)` coordinates (A952) a capped twisted staircase
`cOf e = w·2^s·(3^k − 2^j)` is a path of the mirror game `M : x ↦ 2x, x ↦ (x+1)/3` from `2^a·w` to `2^b·w` with `k`
thirds and net `j` doublings (excess `δ = j − k`).  By `LP` the only equal-count cycle of `M` is `1 ↔ 2`, so an
unbounded family (fixed `δ`, all large `k`) must pad through `1 ↔ 2`: it exists iff `w` and `1` are mutually reachable
in `M` — the inverse game of the relaxed map `(x ↦ 3x − 1, x ↦ x/2)`, i.e. relaxed `3x+1` on the negative integers.

* `cOf_mod_three` : `cOf (h :: t) % 3 = 2^h % 3 ≠ 0`.
* `no_twisted_of_three_dvd` : if `3 ∣ q` there is no `e ≠ []` with `cOf e = q·D` — lines with `3 ∣ w` (exactly the
  lines of trivial holes `δ ≡ 2 mod 3`) admit no twisted staircase at all.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem cOf_mod_three (h : Nat) (t : List Nat) : cOf (h :: t) % 3 = 2 ^ h % 3 := by
  simp only [cOf]; omega

theorem no_twisted_of_three_dvd {e : List Nat} {q D : Nat} (hne : e ≠ []) (h3 : 3 ∣ q) :
    cOf e ≠ q * D := by
  intro hc
  obtain ⟨h, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  have h1 := cOf_mod_three h t
  have h2 : cOf (h :: t) % 3 = 0 := by rw [hc]; exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right h3 D)
  have h3' := two_pow_mod_three h
  omega

#print axioms cOf_mod_three
#print axioms no_twisted_of_three_dvd

end RelaxedCollatz.Hole35Light
