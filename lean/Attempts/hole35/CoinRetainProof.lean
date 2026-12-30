import Attempts.hole35.CoinRetainTable
import Attempts.hole35.CoinSelected

/-! An unconditional lower bound for the limiting ternary law on a cylinder. -/
namespace RelaxedCollatz.Hole35Light.Sparse.Coin

theorem lower : Lower := by
  obtain ⟨q,y,h⟩ := Retain.lower_table
  exact ⟨q,y,(1/2)/2,by norm_num,Retain.selected_lower h⟩

#print axioms lower
end RelaxedCollatz.Hole35Light.Sparse.Coin
