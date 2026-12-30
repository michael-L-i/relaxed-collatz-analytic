import Attempts.hole35.CoinCancel

/-! A finite product of the two maps x ↦ x/2 and x ↦ (1 + 3x)/2.
The Fourier parameter absorbs the common denominator, so at depth d
the argument z represents the character with value z^(2^d) on 1. -/
namespace RelaxedCollatz.Hole35Light.Sparse.Coin
open Finset
open ReverseFourier (whiteCost cost_mem white_factor pairFactor)
noncomputable section

def poly : ℕ → ℂ → ℂ
  | 0, _ => 1
  | d+1, z => (poly d z + z^(2^d) * poly d (z^3))/2

theorem poly_norm (d : ℕ) {z : ℂ} (hz : ‖z‖ = 1) : ‖poly d z‖ ≤ 1 := by
  induction d generalizing z with
  | zero => simp [poly]
  | succ d ih =>
    rw [poly,norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num)]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_pow,hz,one_pow,one_mul]
    linarith [ih hz,ih (z := z^3) (by rw [norm_pow,hz,one_pow])]

def coeff (u : ℂ) (w : Fin 3) : ℂ :=
  match w.val with
  | 0 => 1
  | 1 => (u + u^2)/2
  | _ => u^5

theorem poly_pair (d : ℕ) (z : ℂ) :
    poly (d+2) z = ∑ w : Fin 3, (weight w : ℂ) * coeff (z^(2^d)) w *
      poly d (z^(3^w.val)) := by
  rw [poly,poly,poly]
  norm_num [Fin.sum_univ_succ,weight,coeff,← pow_mul,pow_succ (2:ℕ) d]
  rw [mul_comm 3 (2^d),pow_mul,pow_mul]
  ring

theorem coeff_bound {u : ℂ} (hu : ‖u‖ = 1) (w : Fin 3) : ‖coeff u w‖ ≤ 1 := by
  have h := norm_add_le u (u^2)
  rw [norm_pow, hu,one_pow] at h
  fin_cases w <;> norm_num [coeff,norm_div,norm_pow,hu,div_le_iff₀] <;> linarith


open scoped Classical
def bright (u : ℂ) : Bool := decide (‖coeff u 1‖ ≤ whiteCost)

theorem bright_angle {θ : ℝ} (lo : Real.pi / 1000 ≤ |θ|) (hi : |θ| ≤ Real.pi / 2) :
    bright (Complex.exp ((-2 * θ : ℝ) * Complex.I)) = true := by
  unfold bright
  rw [decide_eq_true_eq]
  have e : coeff (Complex.exp ((-2 * θ : ℝ) * Complex.I)) 1 = Complex.exp ((6 * θ : ℝ) * Complex.I) * pairFactor θ := by
    change (Complex.exp _ + Complex.exp _ ^ 2) / 2 = _
    rw [← Complex.exp_nat_mul,pairFactor, ← mul_div_assoc, mul_add, ← Complex.exp_add, ← Complex.exp_add]
    push_cast
    congr 3 <;> ring
  rw [e,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  exact white_factor lo hi

theorem pair_charge (d : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖poly (d+2) z‖ ≤ ∑ w : Fin 3,
      weight w * charge (bright (z^(2^d))) w * ‖poly d (z^(3^w.val))‖ := by
  rw [poly_pair]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro w _
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_nonneg w)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg w)
  unfold charge
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq, bright,decide_eq_true_eq] at h
    rw [h.2]
    exact h.1
  · exact coeff_bound (by rw [norm_pow,hz,one_pow]) _

#print axioms poly_pair
#print axioms bright_angle
#print axioms pair_charge
end
end RelaxedCollatz.Hole35Light.Sparse.Coin
