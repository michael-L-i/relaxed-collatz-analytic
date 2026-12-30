import Attempts.hole35.CoinProject
import Attempts.hole35.CoinCompare
import Attempts.hole35.CoinRetain

/-! A uniform positive lower bound on the selected sums passes to every
higher ternary precision with the same constant. -/
namespace RelaxedCollatz.Hole35Light.Sparse.Coin.Retain
open Finset Filter
noncomputable section

theorem selected_lower {q y : ℕ} {δ : ℝ}
    (h : ∀ᶠ j in atTop, ∀ a : ℕ, a ≡ y [MOD 3^q] →
      δ ≤ bundle (Γ j) (b j) (density (b j)) a) :
    ∀ k ≥ q, ∀ a : ℕ, a ≡ y [MOD 3^q] → δ ≤ density k a := by
  intro k hk a ha
  by_contra! bad
  have pos : 0 < δ - density k a := sub_pos.mpr bad
  obtain ⟨M,hM⟩ := exists_nat_gt ((3:ℝ)^k / (δ - density k a))
  obtain ⟨L,mix⟩ := mean_mixing 1
  obtain ⟨j,hj,large⟩ := (h.and (eventually_ge_atTop (k+M+L))).exists
  have bj : k + M + L < b j := by unfold b; omega
  have gapBound : gap (d j + b j) (bundle (words (d j)) (b j) (density (b j)))
      (density (d j + b j)) ≤ 1 / (b j:ℝ) := by
    apply gap_all le_rfl
    intro n hn
    simpa only [pow_one] using mix n (b j) (by omega) hn
  have big (z : ℕ) (e : z ≡ a [MOD 3^k]) :
      δ ≤ bundle (words (d j)) (b j) (density (b j)) z := by
    refine (hj z ((e.of_dvd (pow_dvd_pow 3 hk)).trans ha)).trans ?_
    apply sum_le_sum_of_subset_of_nonneg
    · exact fun w hw => mem_words.mpr (length hw)
    intro w _ _
    unfold push pushZ
    split
    · exact mul_nonneg (by unfold scale; positivity) (density_nonneg _ _)
    · exact le_rfl
  have low := density_lower (by omega : k ≤ d j + b j) _ big gapBound
  have small : 1 / (b j:ℝ) * 3^k < δ - density k a := by
    rw [one_div,inv_mul_eq_div,div_lt_iff₀ (Nat.cast_pos.mpr (by omega : 0 < b j)),mul_comm]
    exact (div_lt_iff₀ pos).mp (hM.trans (Nat.cast_lt.mpr (by omega : M < b j)))
  linarith

#print axioms selected_lower
end
end RelaxedCollatz.Hole35Light.Sparse.Coin.Retain
