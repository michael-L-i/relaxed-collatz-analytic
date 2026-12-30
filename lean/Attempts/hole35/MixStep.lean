import Attempts.hole35.MixParseval

/-! Remove the lower binary characters by averaging the two lifts of
each parent. Only characters z with z^N = -1 enter the L¹ estimate. -/
namespace RelaxedCollatz.Hole35Light.Mix
open Finset
noncomputable section

def diff (N : ℕ) (f : ℕ → ℝ) (a : ℕ) : ℝ :=
  f a - (f (a%N) + f (a%N+N))/2

def deviation (N : ℕ) (f : ℕ → ℝ) : ℝ := ∑ a ∈ range (2*N), |diff N f a|

variable {N : ℕ} {z : ℂ}

theorem split_ft (N : ℕ) (f : ℕ → ℝ) (z : ℂ) :
    ft (2*N) f z = ∑ a ∈ range N, ((f a : ℂ) + f (a+N) * z^N) * z^a := by
  rw [ft,two_mul,sum_range_add,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [add_comm N a,pow_add]; ring

theorem diff_pair (f : ℕ → ℝ) {a : ℕ} (ha : a < N) :
    diff N f a = (f a - f (a+N))/2 ∧ diff N f (a+N) = (f (a+N) - f a)/2 := by
  simp only [diff,Nat.add_mod_right,Nat.mod_eq_of_lt ha]
  constructor <;> ring

theorem diff_ft (f : ℕ → ℝ) (h : z^(2*N) = 1) :
    ft (2*N) (diff N f) z = if z^N = -1 then ft (2*N) f z else 0 := by
  rw [split_ft,split_ft]
  split
  · rename_i g
    apply sum_congr rfl
    intro a ha
    obtain ⟨h1,h2⟩ := diff_pair f (mem_range.mp ha)
    rw [g,h1,h2]
    push_cast
    ring
  · rename_i g
    rw [mul_comm 2 N,pow_mul] at h
    have e := (sq_eq_one_iff.mp h).resolve_right g
    refine sum_eq_zero fun a ha => ?_
    obtain ⟨h1,h2⟩ := diff_pair f (mem_range.mp ha)
    rw [e,h1,h2]
    push_cast
    ring

theorem energy_bound {f : ℕ → ℝ} {P : ℝ}
    (nn : ∀ a ∈ range N, 0 ≤ f a)
    (mass : ∑ a ∈ range N, f a ≤ 1)
    (peak : ∀ a ∈ range N, N * f a ≤ P^2) :
    N * ∑ a ∈ range N, f a^2 ≤ P^2 := by
  rw [mul_sum]
  calc
    _ ≤ ∑ a ∈ range N, P^2 * f a := by
      apply sum_le_sum
      intro a ha
      rw [sq (f a), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (peak a ha) (nn a ha)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_of_le_one_right (sq_nonneg _) mass

theorem transfer {f g : ℕ → ℝ} {P ε : ℝ} (hn : 0 < N) (hP : 0 ≤ P)
    (he : 0 ≤ ε) (nn : ∀ a ∈ range (2*N), 0 ≤ g a)
    (mass : ∑ a ∈ range (2*N), g a ≤ 1)
    (peak : ∀ a ∈ range (2*N), (↑(2*N:ℕ):ℝ) * g a ≤ P^2)
    (decay : ∀ z : ℂ, z^N = -1 → ‖ft (2*N) f z‖ ≤ ε * ‖ft (2*N) g z‖) :
    deviation N f ≤ ε * P := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / ↑(2*N:ℕ))
  have hp : IsPrimitiveRoot ζ (2*N) := Complex.isPrimitiveRoot_exp _ (by positivity)
  have s : (deviation N f)^2 ≤ (ε * P)^2 := by
    apply (first_norm_sq hp (diff N f)).trans
    rw [mul_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (energy_bound nn mass peak) (sq_nonneg ε))
    rw [← parseval hp,mul_sum]
    apply sum_le_sum
    intro i _
    have e : (ζ^i)^(2*N) = 1 := by
      rw [← pow_mul,mul_comm,pow_mul,hp.pow_eq_one,one_pow]
    rw [diff_ft f e,← mul_pow]
    split
    · exact pow_le_pow_left₀ (norm_nonneg _) (decay _ (by assumption)) _
    · simp [sq_nonneg]
  exact le_of_sq_le_sq s (by positivity)

#print axioms transfer
end
end RelaxedCollatz.Hole35Light.Mix
