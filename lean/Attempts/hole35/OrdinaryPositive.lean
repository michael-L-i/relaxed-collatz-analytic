import Attempts.hole35.OrdinaryCylinder

/-! A single high value and summable downward errors suffice for the
ordinary argument. No hypothesis about the average on every lift. -/
namespace RelaxedCollatz.Hole35Light.Sparse
open Finset Filter Topology

theorem stable_residue (base : ℕ) (g : ℕ → ℕ → ℝ) (q : ℕ → ℕ)
    (per : ∀ j a b, a ≡ b [MOD base^q j] → g j a = g j b)
    {p : ℝ} (hp : 0 < p) (peak : ∃ᶠ j in atTop, ∃ y, p ≤ g j y)
    {e : ℕ → ℝ} (he : Summable e)
    (loss : ∀ᶠ j in atTop, ∀ a, g j a - g (j+1) a ≤ e j) :
    ∃ Q y : ℕ, ∀ᶠ j in atTop, ∀ a : ℕ, a ≡ y [MOD base^Q] → p/2 ≤ g j a := by
  obtain ⟨n,hn⟩ := Metric.cauchySeq_iff.mp he.hasSum.tendsto_sum_nat.cauchySeq
    (p/2) (by positivity)
  obtain ⟨m,hm⟩ := eventually_atTop.1 loss
  obtain ⟨i,⟨y,hy⟩,hin,him⟩ := (peak.and_eventually
    ((eventually_ge_atTop n).and (eventually_ge_atTop m))).exists
  refine ⟨q i,y,?_⟩
  filter_upwards [eventually_ge_atTop i] with j hj
  intro a ha
  have small : ∑ k ∈ Ico i j, e k < p/2 := by
    rw [sum_Ico_eq_sub _ hj]
    have u := hn j (hin.trans hj) i hin
    rw [Real.dist_eq] at u
    exact (le_abs_self _).trans_lt u
  have bound : g i a - g j a ≤ ∑ k ∈ Ico i j, e k := by
    clear small
    induction j,hj using Nat.le_induction with
    | base => simp
    | succ j h ih =>
      rw [sum_Ico_succ_top h]
      linarith only [ih,hm j (him.trans h) a]
  rw [per i a y ha] at bound
  linarith

#print axioms stable_residue
end RelaxedCollatz.Hole35Light.Sparse
