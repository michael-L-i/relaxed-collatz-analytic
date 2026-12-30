import Attempts.hole35.SelectedAverage

/-! Weighted pushforwards on periodic integer tables. -/
namespace RelaxedCollatz.Hole35Light.ReverseWord.Selected
open Finset
noncomputable section

def push (w : Word) (h : ℕ → ℝ) (z : ℕ) :=
  grid w.length (bits w) h (3^w.length * z + num w)

theorem bits_append (u w : Word) :
    bits (u ++ w) = bits w + bits u := by
  induction u <;> simp_all [bits,add_assoc]

theorem push_eval {w : Word} {z y : ℕ} (hy : Fits z w y) (h : ℕ → ℝ) :
    push w h z = slope w.length (bits w) * h y := by
  rw [push,grid,← hy,ite_eq_left (dvd_mul_right _ _),
    Nat.mul_div_cancel_left _ (by positivity)]

theorem push_append (u w : Word) (h : ℕ → ℝ) (z : ℕ) :
    push (u ++ w) h z = push w (push u h) z := by
  by_cases hd : 2^bits w ∣ 3^w.length * z + num w
  · obtain ⟨y,hy⟩ := hd
    have e : 3^(u ++ w).length*z + num (u ++ w) =
        2^bits w * (3^u.length * y + num u) := by
      rw [num_append,List.length_append,pow_add,← add_assoc,mul_assoc,← mul_add,hy]
      ring
    rw [push_eval (show Fits z w y from hy.symm),push,push,e,grid,grid,
      bits_append,pow_add,
      ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (by positivity)]
    simp only [Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2^bits w)]
    split
    · rw [List.length_append,slope,slope,slope,pow_add,pow_add]; ring
    · simp
  have hn : ¬ 2^bits (u++w) ∣ 3^(u++w).length * z + num (u++w) :=
    fun e => hd (truncate_div (by rw [bits_append]; omega) e)
  simp only [push,grid,ite_eq_right hd,ite_eq_right hn]


theorem grid_lift {h : ℕ → ℝ} {b s q : ℕ} (hp : ∀ x y, x ≡ y [MOD 2^b] → h x = h y)
    (le : s + b ≤ q) (d x : ℕ) : grid d s h (x % 2^q) = grid d s h x := by
  have hs : s ≤ q := by omega
  have e : 2^q = 2^s * 2^(q-s) := by rw [← pow_add,Nat.add_sub_of_le hs]
  have eq : h (x % 2^q / 2^s) = h (x / 2^s) := by
    rw [e,Nat.mod_mul_right_div_self]
    exact hp _ _ ((Nat.ModEq.of_dvd (pow_dvd_pow 2 (by omega : b ≤ q-s)))
      (Nat.mod_modEq _ _))
  simp only [grid, Nat.dvd_mod_iff (pow_dvd_pow 2 hs),eq]

theorem push_period {h : ℕ → ℝ} {w : Word} {b q : ℕ}
    (hp : ∀ x y, x ≡ y [MOD 2^b] → h x = h y)
    (le : bits w + b ≤ q) (x y : ℕ) (e : x ≡ y [MOD 2^q]) : push w h x = push w h y := by
  rw [push,push,← grid_lift hp le w.length (3^w.length*x + num w),
    ← grid_lift hp le w.length (3^w.length*y + num w)]
  exact congrArg _ ((e.mul_left (3^w.length)).add_right (num w) :
    (3^w.length*x + num w) % 2^q = (3^w.length*y + num w) % 2^q)

def bundle (S : Finset Word) (h : ℕ → ℝ) (z : ℕ) : ℝ :=
  ∑ w ∈ S, push w h z


#print axioms push_append
#print axioms push_period
end
end RelaxedCollatz.Hole35Light.ReverseWord.Selected
