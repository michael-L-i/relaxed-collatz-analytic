import Attempts.hole35.CoinCompare
import Attempts.hole35.CoinRetainMass

/-! Mean error of the signed input to the selected block increment. -/
namespace RelaxedCollatz.Hole35Light.Sparse.Coin.Retain
open Finset Filter
noncomputable section

theorem increment_bound_of_le {K : ℝ} (hK : 3 ≤ K) :
    ∀ᶠ j in atTop, gap (b j + b (j+1))
      (bundle (accepted j) (b (j+1)) (density (b (j+1)))) (density (b j)) ≤ K / (j:ℝ)^6 := by
  obtain ⟨L,mix⟩ := mean_mixing 6
  have h := tendsto_pow_const_mul_const_pow_of_lt_one 6
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  filter_upwards [eventually_ge_atTop (L+1),h.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ)<1))] with j hj he
  have hp : 0 < j := by omega
  let q := b j + b (j+1)
  let ε := 1/(j:ℝ)^6
  have hh (m n : ℕ) (hm : j ≤ m) (hn : m ≤ n) : distance limitLaw m n ≤ ε := by
    apply (mix n m (by omega) hn).trans
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hm) _)
  have hrej : 1 - ((accepted j).card:ℝ)/2^b j ≤ ε := by
    apply (reject j).trans
    apply (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      (show j ≤ j+2 by omega)).trans
    unfold ε
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact he.le
  have h1 := gap_rejection (show accepted j ⊆ words (b j) from filter_subset _ _)
    (show b j + b (j+1) ≤ q from le_rfl)
  have h2 := gap_all (show b j + b (j+1) ≤ q from le_rfl)
    (hh (b (j+1)) · (by unfold b; omega))
  have h3 : gap q (density q) (density (b j)) ≤ ε := by
    have hb : b j ≤ q := by unfold q; omega
    unfold gap
    simp_rw [abs_sub_comm (density q _)]
    rw [density_distance hb]
    exact hh _ _ (by unfold b; omega) hb
  apply (gap_triangle q _ (bundle (words (b j)) (b (j+1)) (density (b (j+1)))) _).trans
  apply (add_le_add (h1.le.trans hrej) ((gap_triangle q _ (density q) _).trans
    (add_le_add h2 h3))).trans
  apply le_trans _ (div_le_div_of_nonneg_right hK (by positivity))
  unfold ε
  exact le_of_eq (by ring)

theorem increment_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ j in atTop, gap (b j + b (j+1))
      (bundle (accepted j) (b (j+1)) (density (b (j+1)))) (density (b j)) ≤ K / (j:ℝ)^6 :=
  ⟨3,by norm_num,increment_bound_of_le le_rfl⟩

#print axioms increment_bound
end
end RelaxedCollatz.Hole35Light.Sparse.Coin.Retain
