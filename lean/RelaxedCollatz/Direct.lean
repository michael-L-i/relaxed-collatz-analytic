import RelaxedCollatz.TrustedMoves
import RelaxedCollatz.Coverage
namespace Independent
theorem checked : claim := by
  intro n hn
  have h := RelaxedCollatz.relaxedCoverage n hn
  induction h with
  | one => exact .refl
  | @double x hx ih =>
    exact .head ⟨hn,hx.pos,Or.inr (two_mul x)⟩ (ih hx.pos)
  | @third x hp hx ih =>
    exact .head ⟨hp,hx.pos,Or.inl rfl⟩ (ih hx.pos)
#print axioms checked
end Independent
