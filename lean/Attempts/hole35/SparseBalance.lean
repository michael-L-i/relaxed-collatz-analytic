import Attempts.hole35.SparseLift

/-! C-R71 §3. The only general analytic input here is the uniform
bounded-error harmonic split over the two and three residue classes. -/
namespace RelaxedCollatz.Hole35Light.Sparse
open Finset
noncomputable section
open scoped Classical

def wt (P : ℕ → Prop) (n : ℕ) : ℝ := if P n then (n : ℝ)⁻¹ else 0
def mass (P : ℕ → Prop) (X : ℕ) := ∑ n ∈ range X, wt P n

theorem wt_nonneg (P : ℕ → Prop) (n : ℕ) : 0 ≤ wt P n := by
  unfold wt; split <;> positivity

theorem thin_iff {P : ℕ → Prop} : Thin P ↔ ∃ C : ℝ, ∀ X, mass P X ≤ C := by
  constructor
  · rintro ⟨C,h⟩
    refine ⟨C,fun X => ?_⟩
    unfold mass wt
    rw [← sum_filter]
    exact h _ fun _ hn => (mem_filter.mp hn).2
  · rintro ⟨C,h⟩
    refine ⟨C,fun s hs => ?_⟩
    obtain ⟨X,hX⟩ := exists_nat_subset_range s
    calc
      _ = ∑ n ∈ s, wt P n := by
        exact sum_congr rfl fun n hn => by simp [wt,hs n hn]
      _ ≤ mass P X := sum_le_sum_of_subset_of_nonneg hX fun _ _ _ => wt_nonneg _ _
      _ ≤ C := h X

theorem mass_diff (P Q : ℕ → Prop) (X : ℕ) :
    mass P X - mass Q X =
      mass (fun n => P n ∧ ¬ Q n) X - mass (fun n => Q n ∧ ¬ P n) X := by
  unfold mass
  rw [← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  by_cases p : P n <;> by_cases q : Q n <;> simp [wt,p,q]

theorem mass_nn (P : ℕ → Prop) (X : ℕ) : 0 ≤ mass P X :=
  sum_nonneg (fun _ _ => wt_nonneg _ _)

def splitInput (G : ℕ → Prop) := ∃ C : ℝ, ∀ X,
  mass (fun n => G (2*n)) X + mass (fun n => G (2*n+1)) X ≤ 2*mass G X+C ∧
  3*mass G X ≤ mass (fun n => G (3*n)) X + mass (fun n => G (3*n+1)) X +
    mass (fun n => G (3*n+2)) X + C

theorem balance {G : ℕ → Prop} (hs : splitInput G)
    (h3 : ∀ n, G (3*n) ↔ G n) (h2 : ∀ n, G n → G (2*n))
    (ha : Thin (fun n => G (3*n+1) ∧ ¬ G n))
    (hb : Thin (fun n => G (3*n+2) ∧ ¬ G (2*n+1))) :
    Thin (fun n => G n ∧ ¬ G (3*n+1)) := by
  obtain ⟨C,h⟩ := hs
  obtain ⟨A,a⟩ := thin_iff.mp ha
  obtain ⟨B,b⟩ := thin_iff.mp hb
  apply thin_iff.mpr
  refine ⟨A+B+2*C, fun X => ?_⟩
  have eq : (fun n => G (3*n)) = G := funext fun n => propext (h3 n)
  have ge : mass G X ≤ mass (fun n => G (2*n)) X := by
    apply sum_le_sum
    intro n _
    by_cases g : G n
    · simp [wt,g,h2 n g]
    · simpa [wt,g] using wt_nonneg (fun n => G (2*n)) n
  obtain ⟨p,q⟩ := h X
  rw [eq] at q
  linarith only [a X,b X,p,q,ge,mass_diff G (fun n => G (3*n+1)) X,
    mass_diff (fun n => G (3*n+2)) (fun n => G (2*n+1)) X,
    mass_nn (fun n => G (2*n+1) ∧ ¬ G (3*n+2)) X]

theorem balanced_good (hl : OrdinaryLower) {m : ℕ} (hm : m % 3 ≠ 0)
    (hs : splitInput (Good m)) : Thin (fun n => Good m n ∧ ¬ Fwd (3*n+1) m) := by
  have u (n : ℕ) : Good m (3*n+1) ↔ Fwd (3*n+1) m := by
    unfold Good; rw [core3_unit (by omega)]
  simp_rw [← u]
  apply balance hs (fun n => by unfold Good; rw [core3_three]) (fun _ => good_double)
  · refine (discrepancy hl hm).mono ?_
    rintro n _ ⟨h,b⟩
    exact ⟨.triple ((u n).mp h),b⟩
  · refine ((discrepancy hl hm).pull (fun n => 2*n+1) 3
      (by intro a b h; change 2*a+1 = 2*b+1 at h; omega) (by intro n hn; omega)).mono ?_
    rintro n _ ⟨h,b⟩
    unfold Good at h
    rw [core3_unit (by omega)] at h
    exact ⟨.triple (by rw [show 3*(2*n+1)+1 = 2*(3*n+2) by ring]; exact fwd_double h), b⟩
#print axioms balanced_good
end
end RelaxedCollatz.Hole35Light.Sparse
