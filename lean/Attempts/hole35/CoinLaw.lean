import Attempts.hole35.CoinWords

/-! Exact finite probability tables for the ordinary coin process. -/
namespace RelaxedCollatz.Hole35Light.Sparse.Coin
open Finset
noncomputable section

def point (m : ℕ) (w : Word) (a : ℕ) : ℝ :=
  if 2^w.length*a ≡ num w [MOD 3^m] then 1 else 0

def law (d m a : ℕ) : ℝ := (∑ w ∈ words d, point m w a)/2^d

theorem append_sum {M : Type*} [AddCommMonoid M] (l k : ℕ) (g : Word → M) :
    ∑ v ∈ words (l+k), g v = ∑ w ∈ words k, ∑ u ∈ words l, g (u++w) := by
  induction l generalizing g with
  | zero => simp [words]
  | succ l ih =>
    rw [Nat.succ_add,sum_words,ih]
    apply sum_congr rfl
    intro w _
    rw [sum_words]
    rfl

end
end RelaxedCollatz.Hole35Light.Sparse.Coin
