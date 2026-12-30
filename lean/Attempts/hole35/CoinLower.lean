import Attempts.hole35.CoinTelescopeLaw

/-! A common positive lower bound for every lift of a fixed ternary cylinder. -/
namespace RelaxedCollatz.Hole35Light.Sparse.Coin

def Lower : Prop :=
  ∃ q y : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ k ≥ q, ∀ a : ℕ, a ≡ y [MOD 3^q] → δ ≤ density k a

end RelaxedCollatz.Hole35Light.Sparse.Coin
