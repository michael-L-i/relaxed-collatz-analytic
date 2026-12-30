import Attempts.hole35.SparseSwitch

/-! C-R71 §2. Finite sums suffice for the 3-adic lift: the contribution
of a recursively surviving discrepancy is contracted by a factor of three. -/
namespace RelaxedCollatz.Hole35Light.Sparse
open Finset
noncomputable section
open scoped Classical

theorem Thin.lift3 {P : ℕ → Prop}
    (u : Thin (fun n => n % 3 ≠ 0 ∧ P n))
    (r : Thin (fun n => P (3*n) ∧ ¬ P n)) : Thin P := by
  obtain ⟨C,hu⟩ := u
  obtain ⟨D,hr⟩ := r
  have hc : 0 ≤ C := by simpa using hu ∅ (by simp)
  have hd : 0 ≤ D := by simpa using hr ∅ (by simp)
  have bound : ∀ k : ℕ, ∀ s : Finset ℕ, (∀ n ∈ s, n ≤ k ∧ P n) →
      ∑ n ∈ s, (n : ℝ)⁻¹ ≤ 2*C+D := by
    intro k
    induction k with
    | zero =>
      intro s hs
      rw [sum_eq_zero (by intro n hn; simp [(Nat.eq_zero_of_le_zero (hs n hn).1)])]
      positivity
    | succ k ih =>
      intro s hs
      rw [← sum_filter_add_sum_filter_not s (fun n => n % 3 ≠ 0)]
      let t := s.filter (fun n => ¬ n % 3 ≠ 0)
      let v := t.image (fun n => n/3)
      have aux : ∀ n ∈ t, 3*(n/3) = n := by
        intro n hn
        have := (mem_filter.mp hn).2
        omega
      have hv : ∀ n ∈ v, n ≤ k ∧ P (3*n) := by
        intro n hn
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hn
        rw [aux y hy]
        have h := hs y (mem_filter.mp hy).1
        exact ⟨by omega,h.2⟩
      have eq : ∑ n ∈ t, (n : ℝ)⁻¹ = (3:ℝ)⁻¹ * ∑ n ∈ v, (n : ℝ)⁻¹ := by
        unfold v
        rw [sum_image, mul_sum]
        · apply sum_congr rfl
          intro n hn
          rw [← mul_inv, ← Nat.cast_ofNat (n:=3) (R:=ℝ), ← Nat.cast_mul, aux n hn]
        · intro a ha b hb he
          change a/3 = b/3 at he
          have := aux a ha
          have := aux b hb
          omega
      have hvb : ∑ n ∈ v, (n : ℝ)⁻¹ ≤ (2*C+D) + D := by
        rw [← sum_filter_add_sum_filter_not v P]
        exact add_le_add (ih _ fun n hn =>
          ⟨(hv n (mem_filter.mp hn).1).1,(mem_filter.mp hn).2⟩)
          (hr _ fun n hn => ⟨(hv n (mem_filter.mp hn).1).2,(mem_filter.mp hn).2⟩)
      rw [eq]
      have h1 := hu (s.filter (fun n => n % 3 ≠ 0)) fun n hn =>
        ⟨(mem_filter.mp hn).2,(hs n (mem_filter.mp hn).1).2⟩
      linarith
  exact ⟨2*C+D, fun s hs => bound (s.sup id) s (fun n hn => ⟨le_sup (f:=id) hn,hs n hn⟩)⟩

def core3 (n : ℕ) : ℕ :=
  if 0 < n ∧ n % 3 = 0 then core3 (n/3) else n
termination_by n
decreasing_by omega

theorem core3_unit {n : ℕ} (hn : n % 3 ≠ 0) : core3 n = n := by
  rw [core3, ite_eq_right (by omega)]

theorem core3_three (n : ℕ) : core3 (3*n) = core3 n := by
  by_cases h : n = 0
  · simp [h]
  rw [core3, ite_eq_left (by omega), Nat.mul_div_cancel_left _ (by decide : 0 < 3)]

def Good (m n : ℕ) := Fwd (core3 n) m

theorem core_drop (hl : OrdinaryLower) (m : ℕ) :
    Thin (fun n => Good m (2*n) ∧ ¬ Good m n) := by
  apply Thin.lift3
  · refine (unit_drops hl m).mono ?_
    rintro n _ ⟨hn,h⟩
    unfold Good at h
    rw [core3_unit hn, core3_unit (n:=2*n) (by omega)] at h
    exact ⟨hn,h⟩
  · refine (unit_drops hl m).mono ?_
    intro n _ h
    unfold Good at h
    rw [show 2*(3*n) = 3*(2*n) by ring, core3_three,core3_three] at h
    exact (h.2 h.1).elim

theorem core3_two (n : ℕ) : core3 (2*n) = 2*core3 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 0
    · subst n
      simp [show core3 0 = 0 by rw [core3]; simp]
    by_cases hu : n % 3 ≠ 0
    · rw [core3_unit hu, core3_unit (n:=2*n) (by omega)]
    · have e : n = 3*(n/3) := by omega
      conv => lhs; rw [e]
      conv => rhs; rw [e]
      rw [show 2*(3*(n/3)) = 3*(2*(n/3)) by ring,core3_three,core3_three,ih _ (by omega)]

theorem fwd_double {m n : ℕ} (h : Fwd n m) : Fwd (2*n) m := by
  apply Fwd.half (by omega)
  simpa using h

theorem good_double {m n : ℕ} (h : Good m n) : Good m (2*n) := by
  unfold Good
  rw [core3_two]
  exact fwd_double h

theorem unit_shift (hl : OrdinaryLower) (m k : ℕ) :
    Thin (fun n => n % 3 ≠ 0 ∧ Fwd (2^k*n) m ∧ ¬ Fwd n m) := by
  induction k with
  | zero =>
    refine (unit_drops hl m).mono ?_
    intro n _ h
    simp at h
  | succ k ih =>
    have g := ih.pull (fun n => 2*n) 2
      (by intro a b h; change 2*a = 2*b at h; omega) (by intro n hn; omega)
    refine ((unit_drops hl m).union g).mono ?_
    rintro n _ ⟨hn,h,b⟩
    by_cases h2 : Fwd (2*n) m
    · exact .inl ⟨hn,h2,b⟩
    · rw [pow_succ, mul_assoc] at h
      exact .inr ⟨by omega,h,h2⟩

theorem shift128 (hl : OrdinaryLower) {m : ℕ} (hm : m % 3 ≠ 0) :
    Thin (fun n => Fwd (128*n) m ∧ ¬ Good m n) := by
  apply Thin.lift3
  · refine (unit_shift hl m 7).mono ?_
    rintro n _ ⟨hu,h,b⟩
    unfold Good at b
    rw [core3_unit hu] at b
    exact ⟨hu,h,b⟩
  · have hd := drops128 hl (m:=m)
    have h2 := hd.pull (fun n => 2*n) 2
      (by intro a b h; change 2*a = 2*b at h; omega) (by intro n hn; omega)
    refine (hd.union h2).mono ?_
    rintro n _ ⟨⟨h,b⟩,g⟩
    unfold Good at b
    rw [core3_three] at b
    have h1 : ¬ Fwd (128*n) m := fun e => g ⟨e,b⟩
    rw [show 128*(3*n) = 3*(128*n) by ring] at h
    have h4 := transfer_three_four hm h
    by_cases h2 : Fwd (2*(128*n)) m
    · exact .inl ⟨h2,h1⟩
    · right
      rw [show 128*(2*n) = 2*(128*n) by ring]
      exact ⟨by rw [← mul_assoc]; exact h4,h2⟩

theorem discrepancy (hl : OrdinaryLower) {m : ℕ} (hm : m % 3 ≠ 0) :
    Thin (fun n => Fwd n m ∧ ¬ Good m n) := by
  refine (shift128 hl hm).mono ?_
  rintro n _ ⟨h,b⟩
  have aux : ∀ k : ℕ, Fwd (2^k*n) m := by
    intro k
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [pow_succ', mul_assoc]
      exact fwd_double ih
  exact ⟨aux 7,b⟩

#print axioms discrepancy
#print axioms core_drop
end
end RelaxedCollatz.Hole35Light.Sparse
