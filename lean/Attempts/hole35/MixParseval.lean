import Attempts.hole35.PairLimit

/-! Parseval and the L¹ transfer estimate for real finite tables in C-R72 §4.
Tables are probabilities rather than densities. The counting Fourier transform
has no normalizing factor, so total variation in first norm costs no factor. -/
namespace RelaxedCollatz.Hole35Light.Mix
open Finset Complex
open scoped ComplexConjugate
noncomputable section

def ft (N : ℕ) (f : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑ a ∈ range N, (f a : ℂ) * z^a

variable {N : ℕ} {ζ : ℂ}

theorem char_inner (hp : IsPrimitiveRoot ζ N) {a b : ℕ}
    (ha : a < N) (hb : b < N) :
    ∑ i ∈ range N, (ζ^i)^a * conj ((ζ^i)^b) = if b = a then (N : ℂ) else 0 := by
  have hnorm : ‖ζ‖ = 1 := hp.norm'_eq_one (by omega)
  have aux (i : ℕ) : (ζ^i)^a * conj ((ζ^i)^b) = (ζ^a * conj (ζ^b))^i := by
    rw [mul_pow,← map_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
      mul_comm i a,mul_comm i b]
  simp_rw [aux]
  have hmul : ζ^b * conj (ζ^b) = 1 := by rw [Complex.mul_conj',norm_pow,hnorm]; simp
  split
  · rename_i h
    subst a
    simp only [hmul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one]
  · rename_i h
    let z := ζ^a * conj (ζ^b)
    have hn : z ≠ 1 := by
      intro e
      have hne : conj (ζ^b) ≠ 0 := right_ne_zero_of_mul (hmul ▸ one_ne_zero)
      exact h (hp.pow_inj hb ha (mul_right_cancel₀ hne (hmul.trans e.symm)))
    have eq : z^N = 1 := by
      unfold z
      rw [mul_pow,← map_pow,← pow_mul,← pow_mul,mul_comm a N,mul_comm b N,pow_mul,
        pow_mul,hp.pow_eq_one]; simp
    exact (mul_eq_zero.mp ((geom_sum_mul z N).trans (sub_eq_zero.mpr eq))).resolve_right
      (sub_ne_zero.mpr hn)

theorem parseval (hp : IsPrimitiveRoot ζ N) (f : ℕ → ℝ) :
    ∑ i ∈ range N, ‖ft N f (ζ^i)‖^2 = (N : ℝ) * ∑ a ∈ range N, (f a)^2 := by
  apply Complex.ofReal_injective
  rw [ofReal_sum,ofReal_mul,ofReal_sum,mul_sum]
  simp only [ofReal_pow, ← Complex.mul_conj',ft,map_sum,sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [sum_comm]
  have aux (b : ℕ) (hb : b ∈ range N) :
      ∑ i ∈ range N, ((f a:ℂ)*(ζ^i)^a)*conj ((f b:ℂ)*(ζ^i)^b) =
      (f a:ℂ)*(f b:ℂ)*(if b = a then (N:ℂ) else 0) := by
    rw [← char_inner hp (mem_range.mp ha) (mem_range.mp hb),mul_sum]
    apply sum_congr rfl
    intro i _
    rw [map_mul,conj_ofReal]; ring
  rw [sum_congr rfl aux,sum_eq_single_of_mem a ha]
  · rw [ite_eq_left rfl,ofReal_natCast]; ring
  · intro b _ h
    rw [ite_eq_right h,mul_zero]

theorem first_norm_sq (hp : IsPrimitiveRoot ζ N) (f : ℕ → ℝ) :
    (∑ a ∈ range N, |f a|)^2 ≤ ∑ i ∈ range N, ‖ft N f (ζ^i)‖^2 := by
  rw [parseval hp]
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,card_range,mul_one,sq_abs] using
    (sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1:ℝ)) (fun a => |f a|))

#print axioms parseval
#print axioms first_norm_sq
end
end RelaxedCollatz.Hole35Light.Mix
