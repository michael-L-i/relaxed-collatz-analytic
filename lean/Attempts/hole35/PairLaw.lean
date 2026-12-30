import Attempts.hole35.PairRun

/-! Exact finite expectations for pair consumption. -/
namespace RelaxedCollatz.Hole35Light.ReverseFourier.PairState
open Finset
noncomputable section

def expect : ℕ → (List (Fin 5) → ℝ) → ℝ
  | 0, f => f []
  | h+1, f => ∑ w, weight w * expect h (fun v => f (w::v))

theorem expect_le (h : ℕ) {f g : List (Fin 5) → ℝ}
    (le : ∀ v, v.length = h → f v ≤ g v) :
    expect h f ≤ expect h g := by
  induction h generalizing f g with
  | zero => exact le [] rfl
  | succ h ih =>
    rw [expect,expect]
    exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
      (ih (fun v hv => le (w::v) (by simp [hv]))) (weight_nonneg _)

theorem expect_congr (h : ℕ) {f g : List (Fin 5) → ℝ}
    (eq : ∀ v, v.length = h → f v = g v) :
    expect h f = expect h g := by
  exact le_antisymm (expect_le h fun v hv => (eq v hv).le)
    (expect_le h fun v hv => (eq v hv).ge)

theorem expect_const (h : ℕ) (c : ℝ) : expect h (fun _ => c) = c := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have e : ∑ w, weight w = 1 := by simpa [charge] using mean_charge false
    simp only [expect,ih,← sum_mul,e,one_mul]

theorem expect_append (h k : ℕ) (f : List (Fin 5) → ℝ) :
    expect (h+k) f = expect h (fun v => expect k (fun w => f (v++w))) := by
  induction h generalizing f with
  | zero => simp [expect]
  | succ h ih =>
    rw [Nat.succ_add,expect,expect]
    exact sum_congr rfl fun w _ => congrArg (weight w * ·) (ih (fun v => f (w::v)))

theorem expect_add (h : ℕ) (f g : List (Fin 5) → ℝ) :
    expect h (fun v => f v + g v) = expect h f + expect h g := by
  induction h generalizing f g with
  | zero => rfl
  | succ h ih =>
    simp only [expect,ih,mul_add,sum_add_distrib]

theorem expect_sum {ι : Type} (h : ℕ) (s : Finset ι) (f : ι → List (Fin 5) → ℝ) :
    expect h (fun v => ∑ i ∈ s, f i v) = ∑ i ∈ s, expect h (f i) := by
  induction h generalizing f with
  | zero => rfl
  | succ h ih =>
    simp only [expect]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro w _
    rw [← mul_sum,ih (fun i v => f i (w::v))]

private theorem shift_sum (g f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (n+1), shift g i * f i = ∑ i ∈ range n, g i * f (i+1) := by
  rw [sum_range_succ']
  simp [shift]

private def integral (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (2*n+1), pm n i * f i

private theorem integral_succ (n : ℕ) (f : ℕ → ℝ) :
    integral (n+1) f =
      (integral n f + integral n (fun i => f (i+1)) + integral n (fun i => f (i+2))) / 3 := by
  unfold integral
  rw [show 2*(n+1)+1 = 2*n+1+2 by omega]
  simp only [pm, smooth,div_mul_eq_mul_div,add_mul,← sum_div,sum_add_distrib]
  rw [shift_sum,shift_sum,shift_sum,sum_range_succ,sum_range_succ,
    pm_zero n (2*n+2) (by omega),pm_zero n (2*n+1) (by omega)]
  simp [sum_range_succ,pm_zero n (2*n+1) (by omega)]

private theorem integral_two (n : ℕ) (f : ℕ → ℝ) :
    integral (n+2) f = ∑ w, weight w * integral n (fun i => f (w.val+i)) := by
  rw [integral_succ,integral_succ,integral_succ,integral_succ]
  simp only [Fin.sum_univ_succ]
  norm_num [weight,add_assoc,Nat.add_comm]
  ring

theorem expect_spent (h : ℕ) (f : ℕ → ℝ) :
    expect h (fun v => f (spent v)) = ∑ i ∈ range (4*h+1), pm (2*h) i * f i := by
  suffices eq : expect h (fun v => f (spent v)) = integral (2*h) f by
    simpa [integral,← mul_assoc] using eq
  induction h generalizing f with
  | zero => simp [expect, integral,pm,spent]
  | succ h ih =>
    rw [expect,Nat.mul_succ,integral_two]
    apply sum_congr rfl
    intro w _
    exact congrArg (weight w * ·) (ih (fun i => f (w.val+i)))

theorem expect_indicator (h : ℕ) (s : Finset ℕ) :
    expect h (fun v => if spent v ∈ s then 1 else 0) = ∑ i ∈ s, pm (2*h) i := by
  rw [expect_spent h (fun i => if i ∈ s then 1 else 0)]
  simp only [mul_ite,mul_one,mul_zero,← sum_filter]
  apply sum_subset (fun i hi => (mem_filter.mp hi).2)
  intro i hi hn
  simp [hi] at hn
  exact pm_zero _ _ (by omega)

#print axioms expect_spent
#print axioms expect_indicator
end
end RelaxedCollatz.Hole35Light.ReverseFourier.PairState
