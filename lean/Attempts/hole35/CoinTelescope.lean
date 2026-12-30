import Attempts.hole35.CoinMixStep

/-! Telescoping differences of adjacent consistent mass tables. -/
namespace RelaxedCollatz.Hole35Light.Sparse.Coin
open Finset
noncomputable section

def Consistent (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ m a : ℕ, a < 3^m → f m a = f (m+1) a + f (m+1) (a + 3^m) + f (m+1) (a + 3^m + 3^m)

def distance (f : ℕ → ℕ → ℝ) (l n : ℕ) : ℝ :=
  ∑ a ∈ range (3^n), |f n a - f l (a % 3^l) / 3^(n-l)|

theorem distance_self (f : ℕ → ℕ → ℝ) (l : ℕ) : distance f l l = 0 := by
  apply sum_eq_zero
  intro a ha
  simp [Nat.mod_eq_of_lt (mem_range.mp ha)]

theorem lift_sum (N : ℕ) (f : ℕ → ℝ) :
    ∑ a ∈ range (3*N), f (a % N) / 3 = ∑ a ∈ range N, f a := by
  rw [show 3*N = N+N+N by omega,sum_range_add,sum_range_add,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  simp only [add_assoc,Nat.add_mod_left,Nat.mod_eq_of_lt (mem_range.mp ha)]
  ring

theorem distance_step {f : ℕ → ℕ → ℝ} (hf : Consistent f) {l n : ℕ} (h : l ≤ n) :
    distance f l (n+1) ≤ deviation (3^n) (f (n+1)) + distance f l n := by
  unfold distance deviation
  rw [pow_succ' 3 n, ← lift_sum (3^n) (fun a => |f n a - f l (a % 3^l) / 3^(n-l)|),
    ← sum_add_distrib]
  apply sum_le_sum
  intro a _
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 h), show n+1-l = n-l+1 by omega,
    pow_succ (3:ℝ), div_mul_eq_div_div] -- normalize powers
  unfold diff
  rw [← hf n _ (Nat.mod_lt _ (by positivity))]
  refine (abs_sub_le _ (f n (a % 3^n) / 3) _).trans ?_
  rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 3)]

theorem power_step {C : ℝ} (hc : 0 ≤ C) {l m : ℕ} (hl : 1 ≤ l) (h : l ≤ m) (A : ℕ) :
    C / (m:ℝ)^(A+2) ≤ C / (l:ℝ)^A * (2/(m:ℝ) - 2/((m:ℝ)+1)) := by
  have hp : 1 ≤ (l:ℝ) := by exact_mod_cast hl
  have hq : (l:ℝ) ≤ m := by exact_mod_cast h
  have hm := hp.trans hq
  rw [pow_add, div_mul_eq_div_div]
  have frac : 1 / (m:ℝ)^2 ≤ 2/(m:ℝ) - 2/((m:ℝ)+1) := by
    have hpos : 0 < (m:ℝ) := by linarith
    field_simp
    linarith
  exact (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_left hc (by positivity)
      (pow_le_pow_left₀ (by positivity) hq A)) (by positivity)).trans
      (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left frac (show 0 ≤ C / (l:ℝ)^A by positivity))

theorem telescope {f : ℕ → ℕ → ℝ} (hf : Consistent f)
    {A L : ℕ} {C : ℝ} (hc : 0 ≤ C)
    (hdev : ∀ m ≥ L, deviation (3^m) (f (m+1)) ≤ C / (m:ℝ)^(A+2))
    {l n : ℕ} (hl : 1 ≤ l) (hL : L ≤ l) (hn : l ≤ n) :
    distance f l n ≤ 2*C / (l:ℝ)^A := by
  have h : distance f l n ≤ C / (l:ℝ)^A * (2/(l:ℝ) - 2/(n:ℝ)) := by
    induction n, hn using Nat.le_induction with
    | base => simp [distance_self]
    | succ m hm ih =>
      refine (distance_step hf hm).trans ?_
      have hs := (hdev m (hL.trans hm)).trans (power_step hc hl hm A)
      push_cast
      linarith only [hs, ih]
  refine h.trans ?_
  have hl' : 1 ≤ (l:ℝ) := by exact_mod_cast hl
  calc
    _ ≤ C / (l:ℝ)^A * 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have ht : 2/(l:ℝ) ≤ 2 := div_le_self (by norm_num) hl'
      exact (sub_le_self _ (by positivity)).trans ht
    _ = _ := by ring

#print axioms telescope
end
end RelaxedCollatz.Hole35Light.Sparse.Coin
