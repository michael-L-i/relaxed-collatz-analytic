import Attempts.hole35.ReverseFourier

/-! C-R72 §§2,4,5. Fixed-length, fixed-cost words have distinct integer
    numerators, whether or not a target has already been specified. -/
namespace RelaxedCollatz.Hole35Light.ReverseWord

theorem has_integer_realization (w : Word) : ∃ x y, Fits x w y := by
  let k := 2 ^ bits w
  have hk : 0 < k := by unfold k; positivity
  have hc : Nat.Coprime (3 ^ w.length) k :=
    ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  obtain ⟨x, _, h⟩ := Nat.exists_mul_mod_eq_of_coprime (k - num w % k) hc hk.ne'
  have dv : k ∣ 3 ^ w.length * x + num w := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, h, Nat.mod_add_mod]
    have he := Nat.mod_lt (num w) hk
    rw [Nat.sub_add_cancel he.le, Nat.mod_self]
  obtain ⟨y, hy⟩ := dv
  exact ⟨x, y, hy.symm⟩

theorem numerator_injective {v w : Word} (hd : v.length = w.length)
    (hs : bits v = bits w) (hn : num v = num w) : v = w := by
  obtain ⟨x, y, h⟩ := has_integer_realization v
  refine unique_same_length h ?_ hd
  unfold Fits at h
  rw [hd, hs, hn] at h
  exact h

#print axioms has_integer_realization
#print axioms numerator_injective
end RelaxedCollatz.Hole35Light.ReverseWord
