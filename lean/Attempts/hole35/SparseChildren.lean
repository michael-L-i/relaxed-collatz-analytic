import Attempts.hole35.SparseSplit

/-! C-R71 §4. Agreement along both binary and all ternary edges,
up to sets of finite harmonic mass. -/
namespace RelaxedCollatz.Hole35Light.Sparse
open Finset
noncomputable section
open scoped Classical

def Agree (P Q : ℕ → Prop) : Prop := Thin (fun n => ¬ (P n ↔ Q n))

variable {P Q R : ℕ → Prop}

theorem Agree.symm (h : Agree P Q) : Agree Q P :=
  Thin.mono h fun _ _ e f => e f.symm

theorem Agree.trans (h : Agree P Q) (g : Agree Q R) : Agree P R := by
  refine (Thin.union h g).mono ?_
  intro n _ e
  by_cases f : P n ↔ Q n
  · exact .inr fun u => e (f.trans u)
  · exact .inl f

theorem Agree.pull (h : Agree P Q) (a b : ℕ) (ha : 0 < a) :
    Agree (fun n => P (a*n+b)) (fun n => Q (a*n+b)) := by
  refine Thin.pull h (fun n => a*n+b) (a+b) ?_ ?_
  · intro x y e
    exact Nat.eq_of_mul_eq_mul_left ha (Nat.add_right_cancel e)
  · intro n hn
    rw [add_mul]
    exact ⟨by positivity, Nat.add_le_add_left (Nat.le_mul_of_pos_right b hn) _⟩

theorem fwd_core (hl : OrdinaryLower) {m : ℕ} (hm : m % 3 ≠ 0) :
    Agree (fun n => Fwd n m) (Good m) := by
  refine ((discrepancy hl hm).union (core_to_triple hl hm)).mono ?_
  intro n _ e
  by_cases h : Fwd n m
  · exact .inl ⟨h,fun g => e (iff_of_true h g)⟩
  · exact .inr ⟨by tauto, fun g => h (.triple g)⟩

theorem triple_add (hl : OrdinaryLower) {m : ℕ} (hm : m % 3 ≠ 0) :
    Agree (fun n => Fwd (3*n+1) m) (fun n => Fwd n m) := by
  refine Agree.trans (Q := Good m) ?_ (fwd_core hl hm).symm
  refine ((discrepancy hl hm).union (core_to_triple hl hm)).mono ?_
  intro n _ e
  by_cases h : Fwd (3*n+1) m
  · exact .inl ⟨.triple h,fun g => e (iff_of_true h g)⟩
  · exact .inr ⟨by tauto,h⟩

theorem triple_zero (hl : OrdinaryLower) {m : ℕ} (hm : m % 3 ≠ 0) :
    Agree (fun n => Fwd (3*n) m) (fun n => Fwd n m) := by
  have h := fwd_core hl hm
  have g := h.pull 3 0 (by decide)
  simp only [add_zero,Good,core3_three] at g
  exact g.trans h.symm

theorem double_zero (hl : OrdinaryLower) {m : ℕ} (hm : m % 3 ≠ 0) :
    Agree (fun n => Fwd (2*n) m) (fun n => Fwd n m) := by
  have h := fwd_core hl hm
  have g := h.pull 2 0 (by decide)
  simp only [add_zero] at g
  refine (g.trans ?_).trans h.symm
  refine (core_drop hl m).mono ?_
  intro n _ e
  exact ⟨by by_contra b; exact e ⟨fun q => (b q).elim,good_double⟩,
    fun q => e (iff_of_true (good_double q) q)⟩

theorem four_one (hl : OrdinaryLower) {m : ℕ} (hm : m % 3 ≠ 0) :
    Agree (fun n => Fwd (4*n+1) m) (fun n => Fwd n m) := by
  have a := triple_add hl hm
  have d := double_zero hl hm
  have g := a.pull 4 1 (by decide)
  have j := d.pull 6 2 (by decide)
  have k := d.pull 3 1 (by decide)
  have v : (fun n : ℕ => Fwd (3*(4*n+1)+1) m) = (fun n => Fwd (2*(6*n+2)) m) :=
    funext fun n => by congr 1; ring
  have u : (fun n : ℕ => Fwd (6*n+2) m) = (fun n => Fwd (2*(3*n+1)) m) :=
    funext fun n => by congr 1; ring
  rw [v] at g
  rw [u] at j
  exact g.symm.trans (j.trans (k.trans a))

theorem four_three (hl : OrdinaryLower) {m : ℕ} (hm : m % 3 ≠ 0) :
    Agree (fun n => Fwd (4*n+3) m) (fun n => Fwd (2*n+1) m) := by
  have g := (triple_zero hl hm).pull 4 3 (by decide)
  have j := (four_one hl hm).pull 3 2 (by decide)
  have k := (double_zero hl hm).pull 3 2 (by decide)
  have l := (triple_add hl hm).pull 2 1 (by decide)
  have v : (fun n : ℕ => Fwd (3*(4*n+3)) m) = (fun n => Fwd (4*(3*n+2)+1) m) :=
    funext fun n => by congr 1; ring
  have u : (fun n : ℕ => Fwd (3*(2*n+1)+1) m) = (fun n => Fwd (2*(3*n+2)) m) :=
    funext fun n => by congr 1; ring
  rw [v] at g
  rw [u] at l
  exact g.symm.trans (j.trans (k.symm.trans l))

theorem Thin.parity (h : Thin (fun n => P (2*n))) (g : Thin (fun n => P (2*n+1))) :
    Thin P := by
  obtain ⟨C,h⟩ := thin_iff.mp h
  obtain ⟨D,g⟩ := thin_iff.mp g
  have le (n i : ℕ) (hn : 0 < n) : wt P (2*n+i) ≤ wt (fun n => P (2*n+i)) n := by
    by_cases hp : P (2*n+i)
    · simp only [wt,ite_eq_left hp]
      gcongr
      omega
    · simp [wt,hp]
  have bound (X : ℕ) : mass P (2*X) ≤
      mass (fun n => P (2*n)) X + mass (fun n => P (2*n+1)) X + 1 := by
    induction X with
    | zero => simp [mass]
    | succ X ih =>
      rw [Nat.mul_succ, mass_step P, mass_step P, mass_step, mass_step]
      by_cases hx : X = 0
      · subst X
        norm_num [wt,mass]
        split_ifs <;> norm_num
      · have l := le X 0 (by omega)
        simp only [add_zero] at l
        linarith [le X 1 (by omega)]
  apply thin_iff.mpr
  refine ⟨C+D+1, fun X => ?_⟩
  have u : mass P X ≤ mass P (2*X) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => wt_nonneg _ _
  linarith [bound X,h X,g X]

theorem binary (hl : OrdinaryLower) {m : ℕ} (hm : m % 3 ≠ 0) (i : ℕ) (hi : i < 2) :
    Thin (fun n => ¬ (Fwd (2*n+i) m ↔ Fwd n m)) := by
  interval_cases i
  · exact double_zero hl hm
  · apply Thin.parity
    · have h := (four_one hl hm).trans (double_zero hl hm).symm
      simp only [← mul_assoc,show 2*2 = 4 by rfl]
      exact h
    · simp only [show ∀ n : ℕ, 2*(2*n+1)+1 = 4*n+3 by intro n; ring]
      exact four_three hl hm

theorem ternary (hl : OrdinaryLower) {m : ℕ} (hm : m % 3 ≠ 0) (i : ℕ) (hi : i < 3) :
    Thin (fun n => ¬ (Fwd (3*n+i) m ↔ Fwd n m)) := by
  interval_cases i
  · exact triple_zero hl hm
  · exact triple_add hl hm
  · have g := (double_zero hl hm).pull 3 2 (by decide)
    have l := (triple_add hl hm).pull 2 1 (by decide)
    have u : (fun n : ℕ => Fwd (3*(2*n+1)+1) m) = (fun n => Fwd (2*(3*n+2)) m) :=
      funext fun n => by congr 1; ring
    rw [u] at l
    exact g.symm.trans (l.trans (binary hl hm 1 (by decide)))

#print axioms binary
#print axioms ternary
end
end RelaxedCollatz.Hole35Light.Sparse
