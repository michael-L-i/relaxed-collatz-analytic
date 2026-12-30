import Attempts.hole35.CoinTelescopeLaw

/-! Lower bounds uniform on a class pass to the limiting density from
upper approximations in finite L¹. -/
namespace RelaxedCollatz.Hole35Light.Sparse.Coin
open Finset Filter
noncomputable section

theorem sum_class {f : ℕ → ℕ → ℝ} (hf : Consistent f)
    {k q a : ℕ} (ha : a < 3^k) (le : k ≤ q) :
    (∑ z ∈ range (3^q), if z % 3^k = a then f q z else 0) = f k a := by
  induction q,le using Nat.le_induction with
  | base =>
    rw [sum_eq_single_of_mem a (mem_range.mpr ha),Nat.mod_eq_of_lt ha,ite_eq_left rfl]
    intro z hz hn
    rw [Nat.mod_eq_of_lt (mem_range.mp hz),ite_eq_right hn]
  | succ q le ih =>
    rw [← ih,pow_succ,show 3^q*3 = 3^q+3^q+3^q by omega,
      sum_range_add,sum_range_add,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro z hz
    have e (u : ℕ) : (3^q + u) % 3^k = u % 3^k := by
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (pow_dvd_pow 3 le),zero_add,Nat.mod_mod]
    rw [add_assoc (3^q) (3^q) z,e,e,e,add_comm (3^q) z,add_comm (3^q) (z+3^q)]
    split
    · exact (hf _ _ (mem_range.mp hz)).symm
    · ring

theorem deficit_consistent (δ : ℝ) :
    Consistent (fun q z => δ / 3^q - limitLaw q z) := by
  intro q z hz
  dsimp only
  rw [limit_consistent q z hz,pow_succ]
  ring

theorem density_lower {k q a : ℕ} (le : k ≤ q) {δ ε : ℝ} (f : ℕ → ℝ)
    (large : ∀ z, z ≡ a [MOD 3^k] → δ ≤ f z)
    (close : (∑ z ∈ range (3^q), |f z - density q z|)/3^q ≤ ε) :
    δ - ε * 3^k ≤ density k a := by
  have bd : δ / 3^k - limitLaw k (a % 3^k) ≤ ε := by
    have hh := sum_class (deficit_consistent δ) (Nat.mod_lt a (by positivity : 0 < 3^k)) le
    rw [← hh]
    refine le_trans ?_ close
    rw [sum_div]
    apply sum_le_sum
    intro z _
    split
    · rename_i hz
      have h := large z hz
      rw [density]
      refine le_trans ?_ (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))
      field_simp
      linarith
    · positivity
  rw [limit_period k _ a (Nat.mod_modEq _ _)] at bd
  rw [density]
  have h : (0:ℝ) < 3^k := by positivity
  field_simp at bd
  linarith

#print axioms density_lower
end
end RelaxedCollatz.Hole35Light.Sparse.Coin
