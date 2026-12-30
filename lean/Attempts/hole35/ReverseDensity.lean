import Attempts.hole35.DensityBridge

/-! C-R72. The two analytic estimates are explicit hypotheses.
    The reverse map is defined at zero to keep iteration total. -/

namespace RelaxedCollatz.Hole35Light

def reverseMap (y : ℕ) : ℕ :=
  if y % 3 = 0 then 4 * (y / 3)
  else if y % 3 = 1 then y / 3
  else 2 * (y / 3) + 1

theorem reverse_transfer {y m : ℕ} (hm : m % 3 ≠ 0)
    (h : Fwd y m) : Fwd (reverseMap y) m := by
  unfold reverseMap
  split
  · apply transfer_three_four hm
    convert h using 1; omega
  · split
    · apply Fwd.triple
      convert h using 1; omega
    · apply Fwd.triple
      apply Fwd.half (by omega)
      convert h using 1; omega

def ReverseAncestor (x y : ℕ) : Prop := ∃ d : ℕ, reverseMap^[d] y = x

theorem reverse_ancestor_bad {x y m : ℕ} (hm : m % 3 ≠ 0)
    (hx : ¬ Fwd x m) (hy : ReverseAncestor x y) : ¬ Fwd y m := by
  obtain ⟨d, rfl⟩ := hy
  intro good
  apply hx
  clear hx
  induction d with
  | zero => exact good
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact reverse_transfer hm ih

noncomputable def reciprocalMass (P : ℕ → Prop) (X : ℕ) : ℝ := by
  classical
  exact ∑ y ∈ Finset.Icc 1 X, if P y then (y : ℝ)⁻¹ else 0

def SparseFailures (m : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    reciprocalMass (fun y => ¬ Fwd y m) X < ε * Real.log X

def AbundantAncestors (x : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    c * Real.log X ≤ reciprocalMass (ReverseAncestor x) X

theorem reach_of_density_estimates {x m : ℕ} (hm : m % 3 ≠ 0)
    (sparse : SparseFailures m) (abundant : AbundantAncestors x) : Fwd x m := by
  classical
  by_contra bad
  obtain ⟨c, hc, N, lower⟩ := abundant
  obtain ⟨M, upper⟩ := sparse c hc
  have bound : reciprocalMass (ReverseAncestor x) (max N M) ≤
      reciprocalMass (fun y => ¬ Fwd y m) (max N M) := by
    unfold reciprocalMass
    apply Finset.sum_le_sum
    intro y _
    by_cases hy : ReverseAncestor x y
    · simp [hy, reverse_ancestor_bad hm bad hy]
    · simp only [ite_eq_right hy]
      split <;> positivity
  exact (not_lt_of_ge ((lower _ (le_max_left N M)).trans bound))
    (upper _ (le_max_right N M))

theorem coverage_of_density_estimates (sparse : SparseFailures 1)
    (abundant : ∀ x, 0 < x → AbundantAncestors x) : RelaxedCoverage := by
  intro n hn
  exact (reach_iff_fwd_one hn).mpr
    (reach_of_density_estimates (by decide) sparse (abundant n hn))

#print axioms coverage_of_density_estimates
#print axioms reverse_transfer
#print axioms reverse_ancestor_bad
#print axioms reach_of_density_estimates
end RelaxedCollatz.Hole35Light
