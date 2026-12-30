import Attempts.hole35.CoinLower
import Attempts.hole35.CoinStop

/-! From a uniform limit-law lower bound to actual integer predecessors. -/
namespace RelaxedCollatz.Hole35Light.Sparse.Coin

theorem cylinder (h : Lower) : CylinderMass := by
  obtain ⟨q,y,δ,hd,hh⟩ := h
  refine ⟨q,y,δ/2,by positivity,?_⟩
  intro a _ _ ha _
  refine ⟨q,fun k hk => ?_⟩
  exact finite_lower ((half_lt_self hd).trans_le (hh k hk a ha))

theorem ordinary (h : Lower) : OrdinaryLower :=
  ordinary_of_cylinder (cylinder h)

#print axioms ordinary
end RelaxedCollatz.Hole35Light.Sparse.Coin
