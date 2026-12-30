import Attempts.hole35.SparseChildren

/-! Positive lower logarithmic density forces positive proportions on
arbitrarily high dyadic bands. -/
namespace RelaxedCollatz.Hole35Light.Sparse
open Finset
noncomputable section
open scoped Classical

def Large (P : ℕ → Prop) := ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    c * Real.log X ≤ reciprocalMass P X

theorem mass_band (P : ℕ → Prop) (k : ℕ) :
    mass P (2^(k+1)) ≤ mass P (2^k) +
      (((Ico (2^k) (2*2^k)).filter P).card : ℝ) / (2:ℝ)^k := by
  unfold mass
  rw [pow_succ', ← sum_range_add_sum_Ico _ (show 2^k ≤ 2*2^k by omega)]
  apply add_le_add le_rfl
  unfold wt
  rw [← sum_filter,div_eq_mul_inv]
  let t := (Ico (2^k) (2*2^k)).filter P
  calc
    _ ≤ ∑ _i ∈ t, ((2:ℝ)^k)⁻¹ := by
      apply sum_le_sum
      intro i hi
      have h := (mem_Ico.mp (mem_filter.mp hi).1).1
      rw [← one_div, ← one_div]
      exact one_div_le_one_div_of_le (by positivity : 0 < (2:ℝ)^k) (by exact_mod_cast h)
    _ = _ := by simp [t]

theorem mass_bound (P : ℕ → Prop) (X : ℕ) :
    reciprocalMass P X ≤ mass P X + 1 := by
  calc
    _ ≤ mass P (X+1) := by
      unfold reciprocalMass
      change ∑ n ∈ Icc 1 X, wt P n ≤ ∑ n ∈ range (X+1), wt P n
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => wt_nonneg _ _)
      simp only [subset_iff,mem_Icc,mem_range]
      omega
    _ ≤ _ := by
      rw [mass_step]
      apply add_le_add le_rfl
      apply (wt_le P X).trans
      by_cases hx : X = 0
      · simp [hx]
      · apply inv_le_one_of_one_le₀
        exact_mod_cast (by omega : 1 ≤ X)

def OftenLarge (P : ℕ → Prop) := ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
    c * Real.log X ≤ reciprocalMass P X

theorem bands_often {P : ℕ → Prop} (h : OftenLarge P) : ∃ ε : ℝ, 0 < ε ∧ ∀ L : ℕ,
    ∃ k : ℕ, L ≤ k ∧ ε * (2:ℝ)^k ≤ ((Ico (2^k) (2*2^k)).filter P).card := by
  obtain ⟨c,hc,low⟩ := h
  let ε := c * Real.log 2 / 2
  have he : 0 < ε := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold ε; positivity
  refine ⟨ε,he,fun L => ?_⟩
  by_contra! small
  have bound (k : ℕ) (hk : L ≤ k) :
      mass P (2^k) ≤ mass P (2^L) + k*ε := by
    induction k, hk using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (by positivity)
    | succ k hk ih =>
      apply (mass_band P k).trans
      have g := (div_lt_iff₀ (by positivity : 0 < (2:ℝ)^k)).mpr (small k hk)
      push_cast
      linarith
  obtain ⟨j,hj⟩ := exists_nat_gt ((mass P (2^L)+1+ε)/ε)
  obtain ⟨X,hX,hx⟩ := low (2^(max j L))
  let k := Nat.log 2 X
  have hk : max j L ≤ k := Nat.le_log_of_pow_le (by decide) hX
  have h1 : mass P (2^L)+1+ε < (k:ℝ)*ε :=
    (div_lt_iff₀ he).mp (hj.trans_le (Nat.cast_le.mpr ((le_max_left _ _).trans hk)))
  have hp : 0 < X := lt_of_lt_of_le (by positivity) hX
  have hpow : (2:ℝ)^k ≤ X := by exact_mod_cast Nat.pow_log_le_self 2 hp.ne'
  have h2 := (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hpow) hc.le).trans hx
  rw [Real.log_pow] at h2
  have heq : c * ((k:ℝ)*Real.log 2) = 2*((k:ℝ)*ε) := by unfold ε; ring
  rw [heq] at h2
  have hle : mass P X ≤ mass P (2^(k+1)) :=
    sum_le_sum_of_subset_of_nonneg (range_mono (Nat.lt_pow_succ_log_self
      (by decide : 1 < 2) X).le) fun _ _ _ => wt_nonneg _ _
  have hb := bound (k+1) (by omega)
  push_cast at hb
  linarith [mass_bound P X]

theorem Large.often {P : ℕ → Prop} (h : Large P) : OftenLarge P := by
  obtain ⟨c,hc,N,low⟩ := h
  exact ⟨c,hc,fun L => ⟨max L N,le_max_left _ _,low _ (le_max_right _ _)⟩⟩

theorem bands {P : ℕ → Prop} (h : Large P) : ∃ ε : ℝ, 0 < ε ∧ ∀ L : ℕ,
    ∃ k : ℕ, L ≤ k ∧ ε * (2:ℝ)^k ≤ ((Ico (2^k) (2*2^k)).filter P).card := by
  exact bands_often h.often

theorem bands_failure {m : ℕ} (h : ¬ SparseFailures m) : ∃ ε : ℝ, 0 < ε ∧ ∀ L : ℕ,
    ∃ k : ℕ, L ≤ k ∧ ε * (2:ℝ)^k ≤
      ((Ico (2^k) (2*2^k)).filter (fun n => ¬ Fwd n m)).card := by
  unfold SparseFailures at h
  push Not at h
  obtain ⟨ε,he,hu⟩ := bands_often (P := fun n => ¬ Fwd n m) h
  refine ⟨ε,he,fun L => ?_⟩
  obtain ⟨k,hk,hb⟩ := hu L
  refine ⟨k,hk,?_⟩
  convert hb using 4

theorem Large.mono {P Q : ℕ → Prop} (h : Large P) (g : ∀ n, P n → Q n) : Large Q := by
  obtain ⟨c,hc,N,h⟩ := h
  refine ⟨c,hc,N,fun X hX => (h X hX).trans ?_⟩
  apply sum_le_sum
  intro n _
  by_cases hp : P n
  · simp [hp,g n hp]
  · simp only [ite_eq_right hp]
    split <;> positivity

theorem large_fwd (hl : OrdinaryLower) {m : ℕ} (hm : m % 3 ≠ 0) :
    Large (fun n => Fwd n m) := by
  obtain ⟨c,hc,h⟩ := hl
  obtain ⟨N,hN⟩ := h m hm
  have hmp : 0 < m := by omega
  refine Large.mono (P := Anc m) ⟨(m:ℝ)⁻¹*c,by positivity,N,?_⟩ fun n hn => anc_fwd hn
  intro X hX
  rw [mul_assoc]
  exact hN X hX

theorem large_bad {x m : ℕ} (hm : m % 3 ≠ 0) (bad : ¬ Fwd x m)
    (ha : AbundantAncestors x) : Large (fun n => ¬ Fwd n m) :=
  Large.mono (P := ReverseAncestor x) ha fun _ h => reverse_ancestor_bad hm bad h

#print axioms bands
#print axioms bands_failure
#print axioms large_fwd
#print axioms large_bad
end
end RelaxedCollatz.Hole35Light.Sparse
