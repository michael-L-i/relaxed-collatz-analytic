import Attempts.hole35.MixStep

/-! Ternary adjacent scale smoothing. -/
namespace RelaxedCollatz.Hole35Light.Sparse.Coin
open Finset Mix
noncomputable section

def diff (N : ℕ) (f : ℕ → ℝ) (a : ℕ) : ℝ :=
  f a - (f (a%N) + f (a%N+N) + f (a%N+N+N))/3

def deviation (N : ℕ) (f : ℕ → ℝ) : ℝ := ∑ a ∈ range (3*N), |diff N f a|

variable {N : ℕ} {z : ℂ}

theorem triple_sum {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∑ a ∈ range (3*N), f a = ∑ a ∈ range N, (f a + f (a+N) + f (a+N+N)) := by
  rw [show 3*N=N+N+N by omega,sum_range_add,sum_range_add,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [add_comm N a,show N+N+a=a+N+N by omega]

theorem split_ft (N : ℕ) (f : ℕ → ℝ) (z : ℂ) :
    ft (3*N) f z = ∑ a ∈ range N,
      ((f a : ℂ) + f (a+N)*z^N + f (a+N+N)*(z^N)^2) * z^a := by
  rw [ft,triple_sum]
  apply sum_congr rfl
  intro a _
  rw [pow_add,pow_add,pow_add]
  ring

theorem diff_ft (f : ℕ → ℝ) (h : z^(3*N) = 1) :
    ft (3*N) (diff N f) z = if z^N = 1 then 0 else ft (3*N) f z := by
  rw [split_ft,split_ft]
  split
  · rename_i g
    refine sum_eq_zero fun a ha => ?_
    simp only [diff,Nat.add_mod_right,Nat.mod_eq_of_lt (mem_range.mp ha),g]
    push_cast
    ring
  · rename_i g
    rw [mul_comm 3 N,pow_mul] at h
    have hx : (z^N-1)*((z^N)^2+z^N+1) = 0 := by linear_combination h
    have e : (z^N)^2 = -z^N-1 := by
      linear_combination (mul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr g)
    apply sum_congr rfl
    intro a ha
    simp only [diff,Nat.add_mod_right,Nat.mod_eq_of_lt (mem_range.mp ha),e]
    push_cast
    ring

theorem transfer {f g : ℕ → ℝ} {P ε : ℝ} (hn : 0 < N) (hP : 0 ≤ P)
    (he : 0 ≤ ε) (nn : ∀ a ∈ range (3*N), 0 ≤ g a)
    (mass : ∑ a ∈ range (3*N), g a ≤ 1)
    (peak : ∀ a ∈ range (3*N), (↑(3*N:ℕ):ℝ) * g a ≤ P^2)
    (decay : ∀ z : ℂ, z^(3*N) = 1 → z^N ≠ 1 → ‖ft (3*N) f z‖ ≤ ε * ‖ft (3*N) g z‖) :
    deviation N f ≤ ε * P := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / ↑(3*N:ℕ))
  have hp : IsPrimitiveRoot ζ (3*N) := Complex.isPrimitiveRoot_exp _ (by positivity)
  have s : (deviation N f)^2 ≤ (ε * P)^2 := by
    apply (first_norm_sq hp (diff N f)).trans
    rw [mul_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (energy_bound nn mass peak) (sq_nonneg ε))
    rw [← parseval hp,mul_sum]
    apply sum_le_sum
    intro i _
    have e : (ζ^i)^(3*N) = 1 := by
      rw [← pow_mul,mul_comm,pow_mul,hp.pow_eq_one,one_pow]
    rw [diff_ft f e,← mul_pow]
    split
    · simp [sq_nonneg]
    · exact pow_le_pow_left₀ (norm_nonneg _) (decay _ e (by assumption)) _
  exact le_of_sq_le_sq s (by positivity)

#print axioms transfer
end
end RelaxedCollatz.Hole35Light.Sparse.Coin
