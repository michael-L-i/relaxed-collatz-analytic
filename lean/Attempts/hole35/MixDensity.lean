import Attempts.hole35.MixPower

/-! Finite densities of the limiting reverse law. -/
namespace RelaxedCollatz.Hole35Light.ReverseWord.Selected
open Finset Mix
noncomputable section

def density (m a : ℕ) : ℝ := 2^m * limitLaw m a

theorem density_period (m a b : ℕ) (h : a ≡ b [MOD 2^m]) : density m a = density m b :=
  congrArg (fun t : ℝ => 2^m * t) (limit_period m a b h)

theorem density_mass (m : ℕ) : ∑ a ∈ range (2^m), density m a = 2^m := by
  unfold density
  rw [← mul_sum,limit_mass,mul_one]

theorem density_nonneg (m a : ℕ) : 0 ≤ density m a :=
  mul_nonneg (by positivity) (limit_nonneg m a)

theorem density_lift (b n : ℕ) (hb : b ≤ n) :
    ∑ a ∈ range (2^n), density b a = 2^n :=
  table_lift _ hb (density_period b) (density_mass b)

theorem density_distance {l n : ℕ} (h : l ≤ n) :
    (∑ a ∈ range (2^n), |density l a - density n a|)/2^n = distance limitLaw l n := by
  rw [sum_div,distance]
  apply sum_congr rfl
  intro a _
  rw [abs_sub_comm,← abs_of_pos (by positivity : (0:ℝ)<2^n),← abs_div,
    sub_div,density,density,limit_period l a (a%2^l) (by simp [Nat.ModEq])]
  have e : (2:ℝ)^n = 2^l * 2^(n-l) := by rw [← pow_add,Nat.add_sub_of_le h]
  rw [e]
  congr 1
  field_simp

theorem bits_upper (w : Word) : bits w ≤ 2*w.length := by
  induction w with
  | nil => simp [bits]
  | cons i w ih =>
    simp only [bits,List.length_cons]
    have hi := i.isLt
    omega

#print axioms density_distance
end
end RelaxedCollatz.Hole35Light.ReverseWord.Selected
