import Attempts.hole35.ReverseDensity
import Mathlib.NumberTheory.Harmonic.Bounds

/-! C-R71 §1. Packing ordinary predecessor trees gives a uniform finite
harmonic-sum bound, including the non-unit switches at multiples of 128.
The analytic ordinary predecessor lower bound is a hypothesis. -/
namespace RelaxedCollatz.Hole35Light.Sparse
open Finset
noncomputable section
open scoped Classical

def Anc (a y : ℕ) : Prop := ∃ i : ℕ, step^[i] y = a

def OrdinaryLower : Prop := ∃ c : ℝ, 0 < c ∧ ∀ a : ℕ, a % 3 ≠ 0 →
  ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    (a : ℝ)⁻¹ * (c * Real.log X) ≤ reciprocalMass (Anc a) X

def Thin (P : ℕ → Prop) : Prop :=
  ∃ C : ℝ, ∀ s : Finset ℕ, (∀ n ∈ s, P n) → ∑ n ∈ s, (n : ℝ)⁻¹ ≤ C

def Switch (m n : ℕ) := n % 3 ≠ 0 ∧ Fwd n m ∧ ¬ Fwd (step n) m
def Drop (m n : ℕ) := Fwd (2*n) m ∧ ¬ Fwd n m

theorem anc_fwd {a y : ℕ} (h : Anc a y) : Fwd y a := by
  obtain ⟨i, rfl⟩ := h
  induction i generalizing y with
  | zero => exact .refl y
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    apply Fwd.trans _ (@ih (step y))
    unfold step
    split
    · exact .half (by assumption) (.refl _)
    · exact .triple (.refl _)

private theorem switch_order {m y i j : ℕ} (hi : Switch m (step^[i] y))
    (hj : Switch m (step^[j] y)) : j ≤ i := by
  by_contra! h
  apply hi.2.2
  refine (anc_fwd (a := step^[j] y) ?_).trans hj.2.1
  refine ⟨j - (i+1), ?_⟩
  rw [← Function.iterate_succ_apply' step i y, ← Function.iterate_add_apply,
    Nat.sub_add_cancel h]

theorem switches_unique {m a b y : ℕ} (ha : Switch m a) (hb : Switch m b)
    (h : Anc a y) (g : Anc b y) : a = b := by
  obtain ⟨i, rfl⟩ := h
  obtain ⟨j, rfl⟩ := g
  rw [le_antisymm (switch_order hb ha) (switch_order ha hb)]

theorem switches_thin (hl : OrdinaryLower) (m : ℕ) : Thin (Switch m) := by
  obtain ⟨c, hc, low⟩ := hl
  refine ⟨2 / c, ?_⟩
  intro s hs
  choose! N hN using low
  obtain ⟨k,hk⟩ := exists_nat_gt (Real.exp 1)
  let X := max k (s.sup N)
  have hX : Real.exp 1 ≤ (X : ℝ) :=
    hk.le.trans (Nat.cast_le.mpr (le_max_left _ _))
  have hlog : 1 ≤ Real.log X := by
    simpa using Real.log_le_log (Real.exp_pos _) hX
  have hpos : 0 < Real.log X := by linarith
  apply le_of_mul_le_mul_right _ (mul_pos hc hpos)
  calc
    _ = ∑ a ∈ s, (a : ℝ)⁻¹ * (c * Real.log X) := sum_mul ..
    _ ≤ ∑ a ∈ s, reciprocalMass (Anc a) X := by
      apply sum_le_sum
      intro a ha
      exact hN a (hs a ha).1 X ((le_sup ha).trans (le_max_right _ _))
    _ ≤ ∑ y ∈ Icc 1 X, (y : ℝ)⁻¹ := by
      unfold reciprocalMass
      rw [sum_comm]
      apply sum_le_sum
      intro y _
      by_cases hy : ∃ a ∈ s, Anc a y
      · obtain ⟨a, ha, h⟩ := hy
        rw [sum_eq_single_of_mem a ha, ite_eq_left h]
        intro b hb ne
        exact ite_eq_right fun g => ne (switches_unique (hs b hb) (hs a ha) g h)
      · push Not at hy
        rw [sum_eq_zero (fun a ha => ite_eq_right (hy a ha))]
        positivity
    _ ≤ 1 + Real.log X := by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
        using harmonic_le_one_add_log X
    _ ≤ 2 / c * (c * Real.log X) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hc.ne']
      linarith

variable {P Q : ℕ → Prop}

theorem Thin.mono (h : Thin P) (hq : ∀ n, 0 < n → Q n → P n) : Thin Q := by
  obtain ⟨C,h⟩ := h
  refine ⟨C, fun s hs => ?_⟩
  have e : ∑ n ∈ s, (n : ℝ)⁻¹ = ∑ n ∈ s.erase 0, (n : ℝ)⁻¹ := by
    symm
    exact sum_subset (erase_subset _ _) (by simp; grind)
  rw [e]
  exact h _ fun n hn => hq n (Nat.pos_of_ne_zero (mem_erase.mp hn).1)
    (hs n (mem_erase.mp hn).2)

theorem Thin.union (h : Thin P) (g : Thin Q) : Thin (fun n => P n ∨ Q n) := by
  obtain ⟨C,h⟩ := h
  obtain ⟨D,g⟩ := g
  refine ⟨C+D, fun s hs => ?_⟩
  rw [← sum_filter_add_sum_filter_not s P]
  exact add_le_add (h _ (fun _ hn => (mem_filter.mp hn).2))
    (g _ fun n hn => (hs n (mem_filter.mp hn).1).resolve_left (mem_filter.mp hn).2)

theorem Thin.pull (h : Thin P) (f : ℕ → ℕ) (K : ℕ) (hinj : Function.Injective f)
    (hb : ∀ n, 0 < n → 0 < f n ∧ f n ≤ K*n) : Thin (fun n => P (f n)) := by
  obtain ⟨C,h⟩ := h
  refine ⟨K*C, fun s hs => ?_⟩
  have bound := h (s.image f) (by
    intro y hy
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
    exact hs n hn)
  rw [sum_image hinj.injOn] at bound
  apply le_trans _ (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg K))
  rw [mul_sum]
  apply sum_le_sum
  intro n _
  by_cases hn : n = 0
  · subst n
    simp only [Nat.cast_zero, inv_zero]
    positivity
  obtain ⟨hf,le⟩ := hb n (Nat.pos_of_ne_zero hn)
  have hf' : 0 < (f n : ℝ) := by positivity
  have hn' : 0 < (n : ℝ) := by positivity
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hn' hf', one_mul]
  exact_mod_cast le

theorem unit_drops (hl : OrdinaryLower) (m : ℕ) :
    Thin (fun n => n % 3 ≠ 0 ∧ Drop m n) := by
  refine ((switches_thin hl m).pull (fun n => 2*n) 2 (by intro a b h; change 2*a = 2*b at h; omega)
    (by intro n hn; omega)).mono ?_
  intro n _ h
  exact ⟨by omega, h.2.1, by simpa [step] using h.2.2⟩

private def site (i n : ℕ) := step^[i] (768*n+1)

private theorem site_inj {i : ℕ} (hi : i ≤ 12) : Function.Injective (site i) := by
  intro a b h
  have e := congrArg (step^[12-i]) h
  unfold site at e
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
    Nat.sub_add_cancel hi, ordinary_four_blocks, ordinary_four_blocks] at e
  omega

private theorem site_bound (i n : ℕ) (hn : 0 < n) :
    site i n % 3 ≠ 0 ∧ site i n ≤ (4^i * 769) * n := by
  induction i with
  | zero =>
    simp only [site, Function.iterate_zero_apply, pow_zero, one_mul]
    omega
  | succ i ih =>
    rw [show site (i+1) n = step (site i n) from Function.iterate_succ_apply' ..,
      pow_succ', mul_assoc 4, mul_assoc 4]
    unfold step
    split <;> omega

theorem drops128 (hl : OrdinaryLower) {m : ℕ} :
    Thin (fun n => Drop m (128*n)) := by
  have h : ∀ k ≤ 12, Thin (fun n => ∃ i < k, Switch m (site i n)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0, fun s hs => ?_⟩
      have : s = ∅ := eq_empty_iff_forall_notMem.mpr (by simpa using hs)
      simp [this]
    | succ k ih =>
      intro hk
      have g := (switches_thin hl m).pull (site k) (4^k * 769) (site_inj (by omega))
        (fun n hn => by have := site_bound k n hn; omega)
      refine ((ih (by omega)).union g).mono ?_
      rintro n _ ⟨i,hi,e⟩
      by_cases he : i = k
      · exact .inr (he ▸ e)
      · exact .inl ⟨i,by omega,e⟩
  have exc : Thin (fun n => 256*n = m) := by
    refine ⟨∑ n ∈ Icc 0 m, (n : ℝ)⁻¹, fun s hs => ?_⟩
    apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
    intro n hn
    have := hs n hn
    rw [mem_Icc]; omega
  refine (exc.union (h 12 le_rfl)).mono ?_
  rintro n hn ⟨good,bad⟩
  by_cases he : 256*n = m
  · exact .inl he
  rw [← mul_assoc] at good
  obtain ⟨i,hi,g,b⟩ := switch_at_128 he good bad
  rw [Function.iterate_succ_apply'] at b
  exact .inr ⟨i,hi,(site_bound i n hn).1,g,b⟩

#print axioms unit_drops
#print axioms drops128
end
end RelaxedCollatz.Hole35Light.Sparse
