import Attempts.hole35.SparseBalance

/-! C-R71 §5. Defective parents pay for all missing children. -/
namespace RelaxedCollatz.Hole35Light.Sparse
open Finset
open scoped Classical
noncomputable section

def defect (P : ℕ → Prop) (d n : ℕ) : Prop := ∃ i < d, ¬ (P (d*n+i) ↔ P n)
def err (P : ℕ → Prop) (d a k : ℕ) : ℝ :=
  ∑ i ∈ range k, ∑ n ∈ Ico (a*d^i) ((a+1)*d^i), wt (defect P d) n

theorem partition (f : ℕ → ℝ) (a b u : ℕ) (hab : a ≤ b) :
    ∑ n ∈ Ico a b, ∑ z ∈ Ico (n*u) ((n+1)*u), f z = ∑ z ∈ Ico (a*u) (b*u), f z := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    rw [sum_Ico_succ_top h, ih, sum_Ico_consecutive _ (Nat.mul_le_mul_right u h)
      (Nat.mul_le_mul_right u (Nat.le_succ b))]

private theorem child_bound (P : ℕ → Prop) (n d b : ℕ) (hn : 0 < n) (hnb : n ≤ b) :
    ∑ z ∈ Ico (n*d) ((n+1)*d), (if ¬ P z then (1:ℝ) else 0) ≤
      d * ((if ¬ P n then (1:ℝ) else 0) + b * wt (defect P d) n) := by
  have aux (z : ℕ) (hz : z ∈ Ico (n*d) ((n+1)*d)) :
      (if ¬ P z then (1:ℝ) else 0) ≤
        (if ¬ P n then (1:ℝ) else 0) + b * wt (defect P d) n := by
    have h0 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) (wt_nonneg (defect P d) n)
    by_cases hp : P n
    · by_cases hq : P z
      · simpa [hp,hq] using h0
      · have hd : defect P d n := by
          rw [mem_Ico, add_mul, one_mul, mul_comm n d] at hz
          refine ⟨z - d*n, by omega, ?_⟩
          rw [Nat.add_sub_of_le hz.1]
          simp [hp,hq]
        simp only [hp, not_true_eq_false, ite_false, zero_add, hq, not_false_eq_true, ite_true,
          wt, hd]
        rw [← div_eq_mul_inv]
        exact (one_le_div (by positivity : (0:ℝ) < n)).mpr (by exact_mod_cast hnb)
    · by_cases hq : P z <;> simp [hp,hq] <;> linarith
  simpa only [sum_const, Nat.card_Ico, add_mul, one_mul, Nat.add_sub_cancel_left,
    nsmul_eq_mul] using sum_le_sum aux

private theorem misses_eq (P : ℕ → Prop) (s : Finset ℕ) :
    ((s.filter (fun n => ¬ P n)).card : ℝ) =
    ∑ z ∈ s, (if ¬ P z then (1:ℝ) else 0) := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem errors (P : ℕ → Prop) {d a : ℕ} (hd : 2 ≤ d) (ha : 0 < a) (hp : P a) (k : ℕ) :
    (((Ico (a*d^k) ((a+1)*d^k)).filter (fun n => ¬ P n)).card : ℝ) ≤
    (d:ℝ)^k * ((a:ℝ)+1) * err P d a k := by
  simp only [misses_eq]
  induction k with
  | zero => simp [err,hp]
  | succ k ih =>
    have hd' : 0 < d := by omega
    have hle : a*d^k ≤ (a+1)*d^k := Nat.mul_le_mul_right _ (Nat.le_succ _)
    rw [pow_succ, ← mul_assoc, ← mul_assoc (a+1), ← partition _ _ _ _ hle]
    refine (sum_le_sum fun n hn => child_bound P n d ((a+1)*d^k)
      (lt_of_lt_of_le (by positivity) (mem_Ico.mp hn).1) (mem_Ico.mp hn).2.le).trans ?_
    rw [← mul_sum, sum_add_distrib, ← mul_sum]
    refine (mul_le_mul_of_nonneg_left (add_le_add ih le_rfl) (Nat.cast_nonneg d)).trans_eq ?_
    unfold err
    rw [sum_range_succ, pow_succ]
    push_cast
    ring

#print axioms errors
end
end RelaxedCollatz.Hole35Light.Sparse
