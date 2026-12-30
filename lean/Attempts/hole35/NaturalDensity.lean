import Attempts.hole35.TreeConflict

/-! Natural density version of C-R71. The ordinary lower bound remains an input. -/
namespace RelaxedCollatz.Hole35Light.Sparse
open Finset
open scoped Classical

theorem density_one_of_ordinary (hl : OrdinaryLower) {m : ℕ} (hm : m % 3 ≠ 0)
    (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      (((Icc 1 X).filter (fun n => ¬ Fwd n m)).card : ℝ) < ε * X := by
  let bad := fun n => ¬ Fwd n m
  have small : ∃ L : ℕ, ∀ k : ℕ, L ≤ k →
      (((Ico (2^k) (2*2^k)).filter bad).card : ℝ) < ε/4 * (2:ℝ)^k := by
    by_contra! h
    apply conflict (fun n => Fwd n m) (two_defects hl hm) (three_defects hl hm)
      (large_fwd hl hm)
    exact ⟨ε/4,by positivity,h⟩
  obtain ⟨L,hL⟩ := small
  have bound (k : ℕ) (hk : L ≤ k) :
      (((range (2^k)).filter bad).card : ℝ) ≤ (2:ℝ)^L + ε/4 * (2:ℝ)^k := by
    induction k, hk using Nat.le_induction with
    | base =>
      apply le_add_of_le_of_nonneg _ (by positivity)
      exact_mod_cast (card_filter_le (range (2^L)) bad).trans_eq (card_range _)
    | succ k hk ih =>
      have sub : (range (2^(k+1))).filter bad ⊆
          ((range (2^k)).filter bad) ∪ ((Ico (2^k) (2*2^k)).filter bad) := by
        simp only [subset_iff,mem_filter,mem_range,mem_union,mem_Ico,pow_succ']
        intro n hn
        rcases lt_or_ge n (2^k) with h|h
        · exact Or.inl ⟨h,hn.2⟩
        exact Or.inr ⟨⟨h,hn.1⟩,hn.2⟩
      have c := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card sub).trans (card_union_le _ _))
      push_cast at c
      rw [pow_succ (2:ℝ)]
      linarith [hL k hk]
  obtain ⟨J,hJ⟩ := exists_nat_gt ((2:ℝ)^L / (ε/2))
  refine ⟨max J (2^L),fun X hx => ?_⟩
  have hbig := (div_lt_iff₀ (by positivity : 0 < ε/2)).mp
    (hJ.trans_le (Nat.cast_le.mpr (show J ≤ X by omega)))
  let k := Nat.log 2 X
  have hkl : L ≤ k := Nat.le_log_of_pow_le (by decide) (by omega)
  have hX : 0 < X := lt_of_lt_of_le (by positivity : 0 < 2^L) (by omega)
  have hp : (2:ℝ)^k ≤ X := by exact_mod_cast Nat.pow_log_le_self 2 hX.ne'
  have hu : X < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have sub : (Icc 1 X).filter bad ⊆ (range (2^(k+1))).filter bad :=
    filter_subset_filter _ (fun n hn => mem_range.mpr ((mem_Icc.mp hn).2.trans_lt hu))
  have le := (Nat.cast_le.mpr (card_le_card sub)).trans (bound (k+1) (by omega))
  rw [pow_succ (2:ℝ)] at le
  change (((Icc 1 X).filter bad).card : ℝ) < ε * X
  linarith only [le,hbig,mul_le_mul_of_nonneg_left hp he.le]

#print axioms density_one_of_ordinary
end RelaxedCollatz.Hole35Light.Sparse
