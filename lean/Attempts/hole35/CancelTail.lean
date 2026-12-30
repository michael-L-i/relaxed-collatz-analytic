import Attempts.hole35.CancelSmooth

/-! C-R72 §3. Exact exponential moment and the exceptional
    consumption bound for the sum of n uniform trits. -/
open Finset
namespace RelaxedCollatz.Hole35Light.ReverseFourier

private theorem shift_moment (f : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ range (N+1), 2^i * shift f i = 2 * ∑ i ∈ range N, 2^i * f i := by
  rw [sum_range_succ', mul_sum, shift, mul_zero, add_zero]
  exact sum_congr rfl fun i _ => by rw [shift,pow_succ',mul_assoc]

theorem pm_moment (n : ℕ) :
    ∑ i ∈ range (2*n+2), (2:ℝ)^i * pm n i = (7/3:ℝ)^n := by
  induction n with
  | zero => norm_num [pm, sum_range_succ]
  | succ n ih =>
    rw [pm, show 2*(n+1)+2 = 2*n+2+2 by omega]
    simp only [smooth, ← mul_div_assoc, mul_add, ← sum_div, sum_add_distrib]
    rw [shift_moment,shift_moment,shift_moment,sum_range_succ,sum_range_succ,
      pm_zero n (2*n+2) (by omega), pm_zero n (2*n+2+1) (by omega),ih,pow_succ]
    ring

theorem pm_tail (n t : ℕ) (s : Finset ℕ) (h : ∀ i ∈ s, t ≤ i) :
    (2:ℝ)^t * ∑ i ∈ s, pm n i ≤ (7/3:ℝ)^n := by
  rw [mul_sum, ← pm_moment]
  have hs : ∑ i ∈ s, 2^i * pm n i = ∑ i ∈ s ∩ range (2*n+2), 2^i * pm n i := by
    symm
    refine sum_subset inter_subset_left ?_
    intro i hi hh
    simp [hi] at hh
    rw [pm_zero n i (by omega),mul_zero]
  refine le_trans (sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (h i hi)) (pm_nonneg _ _)) ?_
  rw [hs]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun i _ _ =>
    mul_nonneg (by positivity) (pm_nonneg _ _)

theorem pm_pair_tail (r p : ℕ) (s : Finset ℕ) (h : ∀ i ∈ s, 3*r ≤ i) :
    ∑ i ∈ s, pm (2*(r+p)) i ≤ (49/72:ℝ)^r * (7/3:ℝ)^(2*p) := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^(3*r))
  refine (pm_tail _ _ s h).trans_eq ?_
  rw [mul_add, pow_add, pow_mul, pow_mul (2:ℝ), ← mul_assoc, ← mul_pow]
  norm_num

/-- Qualitative form of (4), sufficient to choose the successive black-run
    thresholds. Points above 3r are charged in full. -/
theorem long_return_small (p : ℕ) (hp : 1 ≤ p) (ε : ℝ) (he : 0 < ε) :
    ∃ R : ℕ, 1 ≤ R ∧ ∃ n : ℕ, ∀ {m r : ℕ} {u : ℤ}, n ≤ r →
      ¬ (9 : ℤ) ∣ u → 1000 * |9 ^ r * u| ≤ 2 ^ m →
      ∀ s : Finset ℕ, (∀ i ∈ s, i ≤ 3*r → eligible m r p R u i) →
        ∑ i ∈ s, pm (2*(r+p)) i < ε := by
  let B := ((4*(p+1)+1 : ℕ) : ℝ)
  have hB : 0 < B := by unfold B; positivity
  let δ := ε / (4 * B)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨n,hn⟩ := return_probability δ hd
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt hd
  have hR : 1 / ((j+1:ℕ):ℝ) < δ := by push_cast; exact hj
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 49/72)
    (by norm_num)).mul_const ((7/3:ℝ)^(2*p))
  rw [zero_mul] at ht
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 (ht.eventually
    (gt_mem_nhds (by positivity : 0 < ε/2)))
  refine ⟨j+1,by omega,max n N,?_⟩
  intro m r u hr hu hb s hs
  have h1 := hn (show n ≤ r by omega) hp (show 1 ≤ j+1 by omega) hu hb
    (s.filter (fun i => i ≤ 3*r)) (fun i hi => hs i (mem_filter.mp hi).1 (mem_filter.mp hi).2)
  have h2 := (pm_pair_tail r p (s.filter (fun i => ¬ i ≤ 3*r)) (by
    intro i hi; have := (mem_filter.mp hi).2; omega)).trans_lt (hN r (by omega))
  have h3 : B * (1 / ((j+1:ℕ):ℝ) + δ) ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left (add_le_add hR.le le_rfl) hB.le).trans_eq ?_
    unfold δ
    field_simp
    ring
  rw [← sum_filter_add_sum_filter_not s (fun i => i ≤ 3*r)]
  exact (add_lt_add_of_le_of_lt (h1.trans h3) h2).trans_eq (by ring)

#print axioms long_return_small
end RelaxedCollatz.Hole35Light.ReverseFourier
