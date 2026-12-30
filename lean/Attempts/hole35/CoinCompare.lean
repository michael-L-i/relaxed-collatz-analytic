import Attempts.hole35.CoinStationary
import Attempts.hole35.CoinMean
import Attempts.hole35.CoinAverage

/-! Finite L¹ error for a single block, including the rejection cost. -/
namespace RelaxedCollatz.Hole35Light.Sparse.Coin
open Finset
noncomputable section

theorem push_distance {w : Word} {q b : ℕ} (le : ones w + b ≤ q) :
    (∑ z ∈ range (3^q), |push w b (density b) z -
      push w (q-ones w) (density (q-ones w)) z|)/3^q =
      distance limitLaw b (q-ones w) / 2^w.length := by
  let h := fun z => |density b z - density (q-ones w) z|
  rw [← density_distance (by omega : b ≤ q-ones w),← push_mean w (q-ones w) q h (by omega)]
  congr 1
  apply sum_congr rfl
  intro z _
  rw [push_lift (density_period b) (by omega : b ≤ q-ones w)]
  unfold push pushZ h
  split
  · rw [← mul_sub,abs_mul,abs_of_pos (by unfold scale; positivity : 0 < scale (ones w) w.length)]
  · simp

def gap (q : ℕ) (f g : ℕ → ℝ) : ℝ := (∑ z ∈ range (3^q), |f z - g z|)/3^q

theorem gap_triangle (q : ℕ) (f g h : ℕ → ℝ) :
    gap q f h ≤ gap q f g + gap q g h := by
  unfold gap
  rw [← add_div,← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum fun z _ => abs_sub_le _ _ _) (by positivity)

theorem bundle_density_mass {q k t : ℕ} {S : Finset Word} (hs : S ⊆ words k)
    (hq : k+t ≤ q) :
    (∑ z ∈ range (3^q), bundle S t (density t) z)/3^q = (S.card:ℝ) / 2^k := by
  unfold bundle
  rw [sum_comm,sum_div]
  have e (w : Word) (hw : w ∈ S) :
      (∑ z ∈ range (3^q), push w t (density t) z)/3^q = 1/2^k := by
    have hl := mem_words.mp (hs hw)
    have hb := ones_le w
    rw [push_mean _ _ _ _ (by omega : ones w+t ≤ q),density_mass,
      div_self (by positivity),hl]
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul,mul_one_div]

theorem gap_rejection {q k t : ℕ} {S : Finset Word} (hs : S ⊆ words k)
    (hq : k+t ≤ q) :
    gap q (bundle S t (density t)) (bundle (words k) t (density t)) =
      1 - (S.card:ℝ)/2^k := by
  have e (z : ℕ) :
      |bundle S t (density t) z - bundle (words k) t (density t) z| =
      bundle (words k) t (density t) z - bundle S t (density t) z := by
    rw [abs_sub_comm,abs_of_nonneg]
    apply sub_nonneg.mpr
    apply sum_le_sum_of_subset_of_nonneg hs
    intro w _ _
    unfold push pushZ
    split
    · exact mul_nonneg (by unfold scale; positivity) (density_nonneg _ _)
    · exact le_rfl
  unfold gap
  simp_rw [e]
  rw [sum_sub_distrib,sub_div,bundle_density_mass (Subset.refl _) hq,
    bundle_density_mass hs hq,card_words,Nat.cast_pow,Nat.cast_ofNat,div_self (by positivity)]

theorem gap_all {q k t : ℕ} {ε : ℝ} (hq : k+t ≤ q)
    (h : ∀ n ≥ t, distance limitLaw t n ≤ ε) :
    gap q (bundle (words k) t (density t)) (density q) ≤ ε := by
  have aux (z : ℕ) : |bundle (words k) t (density t) z - density q z| ≤
      ∑ w ∈ words k, |push w t (density t) z - push w (q-ones w) (density (q-ones w)) z| := by
    rw [bundle,stationary q k z (by omega),← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  unfold gap
  apply (div_le_div_of_nonneg_right (sum_le_sum (fun z _ => aux z)) (by positivity)).trans
  rw [sum_comm,sum_div]
  have e (w : Word) (hw : w ∈ words k) :
      (∑ z ∈ range (3^q), |push w t (density t) z - push w (q-ones w) (density (q-ones w)) z|)/3^q ≤
      ε/2^k := by
    have hl := mem_words.mp hw
    have hb := ones_le w
    rw [push_distance (by omega : ones w+t ≤ q),hl]
    exact div_le_div_of_nonneg_right (h _ (by omega)) (by positivity)
  apply (sum_le_sum e).trans
  rw [sum_const,nsmul_eq_mul,card_words,Nat.cast_pow,Nat.cast_ofNat]
  exact le_of_eq (by field_simp)

#print axioms gap_rejection
#print axioms gap_all
end
end RelaxedCollatz.Hole35Light.Sparse.Coin
