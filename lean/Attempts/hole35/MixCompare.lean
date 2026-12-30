import Attempts.hole35.MixStationary
import Attempts.hole35.MixAverage

/-! Finite L¹ error for a single block, including the rejection cost. -/
namespace RelaxedCollatz.Hole35Light.ReverseWord.Selected
open Finset Mix
noncomputable section

def gap (q : ℕ) (f g : ℕ → ℝ) : ℝ := (∑ z ∈ range (2^q), |f z - g z|)/2^q

theorem gap_triangle (q : ℕ) (f g h : ℕ → ℝ) :
    gap q f h ≤ gap q f g + gap q g h := by
  unfold gap
  rw [← add_div,← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum fun z _ => abs_sub_le _ _ _) (by positivity)

theorem bundle_density_mass {q k t : ℕ} {S : Finset Word} (hs : S ⊆ allWords k)
    (hq : 2*k+t ≤ q) :
    (∑ z ∈ range (2^q), bundle S (density t) z)/2^q = (S.card:ℝ) / 3^k := by
  unfold bundle
  rw [sum_comm,sum_div]
  have e (w : Word) (hw : w ∈ S) :
      (∑ z ∈ range (2^q), push w (density t) z)/2^q = 1/3^k := by
    have hl := all_len (hs hw)
    have hb := bits_upper w
    rw [push_average (density_period t) (by omega : bits w+t ≤ q),density_lift _ _ (by omega),
      div_self (by positivity),hl]
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul,mul_one_div]

theorem gap_rejection {q k t : ℕ} {S : Finset Word} (hs : S ⊆ allWords k)
    (hq : 2*k+t ≤ q) :
    gap q (bundle S (density t)) (bundle (allWords k) (density t)) =
      1 - (S.card:ℝ)/3^k := by
  have e (z : ℕ) :
      |bundle S (density t) z - bundle (allWords k) (density t) z| =
      bundle (allWords k) (density t) z - bundle S (density t) z := by
    rw [abs_sub_comm,abs_of_nonneg]
    apply sub_nonneg.mpr
    apply sum_le_sum_of_subset_of_nonneg hs
    intro w _ _
    unfold push grid
    split
    · exact mul_nonneg (slope_pos _ _).le (density_nonneg _ _)
    · exact le_rfl
  unfold gap
  simp_rw [e]
  rw [sum_sub_distrib,sub_div,bundle_density_mass (Subset.refl _) hq,
    bundle_density_mass hs hq,all_card,div_self (by positivity)]

theorem gap_all {q k t : ℕ} {ε : ℝ} (hq : 2*k+t ≤ q)
    (h : ∀ n ≥ t, distance limitLaw t n ≤ ε) :
    gap q (bundle (allWords k) (density t)) (density q) ≤ ε := by
  have aux (z : ℕ) : |bundle (allWords k) (density t) z - density q z| ≤
      ∑ w ∈ allWords k, |push w (density t) z - push w (density (q-bits w)) z| := by
    rw [bundle,stationary q k z (by omega),← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  unfold gap
  apply (div_le_div_of_nonneg_right (sum_le_sum (fun z _ => aux z)) (by positivity)).trans
  rw [sum_comm,sum_div]
  have e (w : Word) (hw : w ∈ allWords k) :
      (∑ z ∈ range (2^q), |push w (density t) z - push w (density (q-bits w)) z|)/2^q ≤
      ε/3^k := by
    have hl := all_len hw
    have hb := bits_upper w
    rw [push_distance (by omega : bits w+t ≤ q),hl]
    exact div_le_div_of_nonneg_right (h _ (by omega)) (by positivity)
  apply (sum_le_sum e).trans
  rw [sum_const,nsmul_eq_mul,all_card]
  exact le_of_eq (by field_simp)

#print axioms gap_rejection
#print axioms gap_all
end
end RelaxedCollatz.Hole35Light.ReverseWord.Selected
