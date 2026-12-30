import Attempts.hole35.ReverseMass
import Attempts.hole35.Cancel

/-! Actual reverse words and paired Fourier cancellation at finite depth.
The variable z contains the inverse denominator of the complete word. -/
namespace RelaxedCollatz.Hole35Light.ReverseFourier
open Finset ReverseWord ReverseWord.Selected
noncomputable section

theorem prepend_sum (d : ℕ) (f : Word → ℂ) :
    ∑ w ∈ allWords (d+1), f w =
      ∑ w ∈ allWords d, (f (0::w) + f (1::w) + f (2::w)) := by
  rw [allWords, sum_image]
  · rw [sum_product, sum_comm]
    apply sum_congr rfl
    intro w _
    simp [Fin.sum_univ_succ,add_assoc]
  · rintro ⟨i,u⟩ _ ⟨j,v⟩ _ h
    simpa using h

theorem append_sum (d : ℕ) (f : Word → ℂ) :
    ∑ w ∈ allWords (d+1), f w =
      ∑ w ∈ allWords d, (f (w++[0]) + f (w++[1]) + f (w++[2])) := by
  induction d generalizing f with
  | zero => rw [prepend_sum]; simp [allWords]
  | succ d ih =>
    rw [prepend_sum,ih,prepend_sum]
    apply sum_congr rfl
    intro w _
    simp only [List.cons_append]
    ring

def poly (d : ℕ) (z : ℂ) : ℂ := (∑ w ∈ allWords d, z^num w) / 3^d

theorem poly_norm (d : ℕ) {z : ℂ} (hz : ‖z‖ = 1) : ‖poly d z‖ ≤ 1 := by
  rw [poly,norm_div,norm_pow,Complex.norm_ofNat,div_le_iff₀ (by positivity),one_mul]
  apply (norm_sum_le _ _).trans
  simp [norm_pow,hz,all_card]

theorem poly_step (d : ℕ) (z : ℂ) :
    poly (d+1) z = (z^(3^d)*(poly d z + poly d (z^2)) + poly d (z^4))/3 := by
  unfold poly
  rw [append_sum, pow_succ (3:ℂ)]
  have h (w : Word) (hw : w ∈ allWords d) :
      z^num (w++[0]) + z^num (w++[1]) + z^num (w++[2]) =
      z^(3^d) * (z^num w + (z^2)^num w) + (z^4)^num w := by
    norm_num [num_append,all_len hw,num,bits,offset,pow_add,pow_mul]
    ring
  rw [sum_congr rfl h,sum_add_distrib,← mul_sum,sum_add_distrib]
  field_simp

def coeff (u : ℂ) (w : Fin 5) : ℂ :=
  match w.val with
  | 0 => u^4
  | 1 => (u^4 + u^5)/2
  | 2 => (u^3 + u^5 + u^4)/3
  | 3 => (u^3 + u^4)/2
  | _ => 1

theorem poly_pair (d : ℕ) (z : ℂ) :
    poly (d+2) z = ∑ w : Fin 5, (weight w : ℂ) * coeff (z^(3^d)) w *
      poly d (z^(2^w.val)) := by
  rw [poly_step,poly_step,poly_step,poly_step]
  have aux (b : ℕ) : (z^b)^(3^d) = (z^(3^d))^b := by rw [← pow_mul,mul_comm,pow_mul]
  rw [pow_succ (3:ℕ) d,pow_mul,aux,aux]
  norm_num [Fin.sum_univ_succ,weight,coeff,← pow_mul]
  ring

theorem coeff_bound {u : ℂ} (hu : ‖u‖ = 1) (w : Fin 5) : ‖coeff u w‖ ≤ 1 := by
  have h (i j : ℕ) : ‖u^i + u^j‖ ≤ 2 := by
    apply (norm_add_le _ _).trans
    norm_num [norm_pow,hu]
  have g : ‖u^3 + u^5 + u^4‖ ≤ 3 := by
    apply (norm_add_le _ _).trans
    rw [norm_pow,hu,one_pow]
    linarith [h 3 5]
  fin_cases w <;> norm_num [coeff,norm_div,norm_pow,hu,div_le_iff₀]
  all_goals first | exact g | apply h

open scoped Classical
def bright (u : ℂ) : Bool := decide (‖coeff u 1‖ ≤ whiteCost)

theorem bright_angle {θ : ℝ} (lo : Real.pi / 1000 ≤ |θ|) (hi : |θ| ≤ Real.pi / 2) :
    bright (Complex.exp ((-2 * θ : ℝ) * Complex.I)) = true := by
  unfold bright
  rw [decide_eq_true_eq]
  have e : coeff (Complex.exp ((-2 * θ : ℝ) * Complex.I)) 1 = pairFactor θ := by
    change (Complex.exp _ ^ 4 + Complex.exp _ ^ 5) / 2 = _
    rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul,pairFactor]
    push_cast
    congr 3 <;> ring
  rw [e]
  exact white_factor lo hi

theorem pair_charge (d : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖poly (d+2) z‖ ≤ ∑ w : Fin 5,
      weight w * charge (bright (z^(3^d))) w * ‖poly d (z^(2^w.val))‖ := by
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
end RelaxedCollatz.Hole35Light.ReverseFourier
