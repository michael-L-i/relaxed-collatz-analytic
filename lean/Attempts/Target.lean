import RelaxedCollatz.Coverage

/-! The former residue target and an explicit statement using the two moves. -/
namespace RelaxedCollatz

theorem target : ∀ n : ℕ, n % 8 = 5 → Reach n :=
  fun n h => relaxedCoverage n (by omega)

/-- A legal move between positive integers, with no parity test on the quotient. -/
def relaxedMove (x y : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ (y = 2 * x ∨ (x % 3 = 1 ∧ y = (x - 1) / 3))

theorem pathFromOne (n : ℕ) (hn : 0 < n) : Relation.ReflTransGen relaxedMove 1 n := by
  have h := relaxedCoverage n hn
  induction h with
  | one => exact .refl
  | @double x _ ih =>
    exact (ih (by omega)).tail ⟨by omega, by omega, Or.inl rfl⟩
  | @third x hp _ ih =>
    exact (ih (by omega)).tail ⟨by omega, hp, Or.inr ⟨by omega, by omega⟩⟩

#print axioms target
#print axioms pathFromOne
end RelaxedCollatz
