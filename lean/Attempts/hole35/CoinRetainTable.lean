import Attempts.hole35.CoinLower
import Attempts.hole35.CoinRetainMass
import Attempts.hole35.CoinRetainGrowth
import Attempts.hole35.CoinBundle
import Attempts.hole35.CoinAverage
import Attempts.hole35.CoinBlockIncrement
import Mathlib.Analysis.PSeries

/-! A lower cylinder for the selected ternary densities. -/
namespace RelaxedCollatz.Hole35Light.Sparse.Coin.Retain
open Finset Filter
noncomputable section

def table (j : ℕ) := bundle (Γ j) (b j) (density (b j))

theorem table_mean (j : ℕ) :
    (∑ a ∈ range (3^(d j + b j)), table j a) / 3^(d j + b j) =
      ((Γ j).card:ℝ) / 2^d j := by
  unfold table bundle
  rw [sum_comm,sum_div]
  have e (w : Word) (hw : w ∈ Γ j) :
      (∑ a ∈ range (3^(d j + b j)), push w (b j) (density (b j)) a) / 3^(d j + b j) =
        1 / 2^d j := by
    have h := ones_le w
    rw [length hw] at h
    rw [push_mean w _ _ _ (by omega),density_mass,div_self (by positivity),length hw]
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul,mul_one_div]

theorem table_peak (j : ℕ) : ∃ y, 1/2 ≤ table j y := by
  by_contra! h
  have a := sum_lt_sum_of_nonempty
    (show (range (3^(d j+b j))).Nonempty from ⟨0,mem_range.mpr (by positivity)⟩) (fun i _ => h i)
  rw [sum_const,card_range,nsmul_eq_mul] at a
  push_cast at a
  have c := mass j
  rw [← table_mean, le_div_iff₀ (by positivity)] at c
  linarith

theorem table_diff (j a : ℕ) :
    table (j+1) a - table j a =
      bundle (Γ j) (b j + b (j+1))
        (fun z => bundle (accepted j) (b (j+1)) (density (b (j+1))) z - density (b j) z) a := by
  have h : ∀ u ∈ accepted j, u.length = b j := by
    intro u hu
    rw [accepted,mem_filter] at hu
    exact mem_words.mp hu.1
  rw [table,table,Γ,bundle_append h,
      bundle_lift (Γ j) (density_period (b j)) (Nat.le_add_right (b j) (b (j+1))),bundle_sub]

private theorem slopes_small {j : ℕ} (hj : 4000 ≤ j) :
    (1/2^(j^2):ℝ) * 3^(b j + b (j+1)) ≤ 1 := by
  rw [one_div, inv_mul_eq_div, div_le_one (by positivity)]
  apply (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3)
    (by norm_num : (3:ℝ) ≤ 2^2) (b j + b (j+1))).trans
  rw [← pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  unfold b
  nlinarith

private theorem depth_bound {j : ℕ} (hj : 1 ≤ j) :
    (d j : ℝ)+1 ≤ 501 * (j:ℝ)^2 := by
  rw [depth]
  exact_mod_cast (by nlinarith : 250*j*(j+1)+1 ≤ 501*j^2)

theorem lower_table :
    ∃ q y : ℕ, ∀ᶠ j in atTop, ∀ a : ℕ, a ≡ y [MOD 3^q] → (1/2)/2 ≤ table j a := by
  obtain ⟨B,hB⟩ := offsets
  obtain ⟨K,hK,inc⟩ := increment_bound
  have he := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 4)).mul_left
    (501 * ((B:ℝ)+1) * K)
  refine stable_residue 3 table (fun j => d j + b j) ?_ (by norm_num : (0:ℝ) < 1/2)
    (Eventually.of_forall table_peak).frequently he ?_
  · intro j a b h
    exact bundle_period (fun _ hv => length hv) _ h
  · filter_upwards [inc,eventually_ge_atTop 4000] with j hj large
    intro a
    refine (le_abs_self _).trans ?_
    rw [abs_sub_comm,table_diff]
    have n : ∀ v ∈ Γ j, (num v:ℝ) ≤ 2^d j*B :=
      fun v hv => by exact_mod_cast hB j v hv
    apply (bundle_smooth (by positivity : (0:ℝ) ≤ B)
      (by positivity : (0:ℝ) ≤ 1/2^(j^2)) (fun _ hv => length hv) n
      (fun _ hv => contraction hv) _ _ _).trans
    unfold gap at hj
    apply le_trans (b := (501 * (j:ℝ)^2) * (((B:ℝ)+1) * (K / (j:ℝ)^6)))
    · exact mul_le_mul (depth_bound (by omega)) (mul_le_mul
        (add_le_add le_rfl (slopes_small large)) hj (by positivity) (by positivity))
        (by positivity) (by positivity)
    · have p : 0 < (j:ℝ) := by exact_mod_cast (by omega : 0 < j)
      exact le_of_eq (by field_simp)

#print axioms lower_table
end
end RelaxedCollatz.Hole35Light.Sparse.Coin.Retain
