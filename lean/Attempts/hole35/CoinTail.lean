import Attempts.hole35.CoinSmooth

/-! C-R72 §3. Exact exponential moment and the exceptional
    consumption bound for the sum of n fair bits. -/
open Finset
namespace RelaxedCollatz.Hole35Light.Sparse.Coin

private theorem shift_moment (f : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ range (N+1), (4/3:ℝ)^i * shift f i = (4/3:ℝ) * ∑ i ∈ range N, (4/3:ℝ)^i * f i := by
  rw [sum_range_succ', mul_sum, shift, mul_zero, add_zero]
  exact sum_congr rfl fun i _ => by rw [shift,pow_succ',mul_assoc]

theorem pm_moment (n : ℕ) :
    ∑ i ∈ range (2*n+2), (4/3:ℝ)^i * pm n i = (7/6:ℝ)^n := by
  induction n with
  | zero => norm_num [pm, sum_range_succ]
  | succ n ih =>
    rw [pm, show 2*(n+1)+2 = 2*n+2+2 by omega]
    simp only [smooth, ← mul_div_assoc, mul_add, ← sum_div, sum_add_distrib]
    rw [shift_moment,sum_range_succ,sum_range_succ,
      pm_zero n (2*n+2) (by omega), pm_zero n (2*n+2+1) (by omega),ih,pow_succ (7/6:ℝ)]
    ring

theorem pm_tail (n t : ℕ) (s : Finset ℕ) (h : ∀ i ∈ s, t ≤ i) :
    (4/3:ℝ)^t * ∑ i ∈ s, pm n i ≤ (7/6:ℝ)^n := by
  rw [mul_sum, ← pm_moment]
  have hs : ∑ i ∈ s, (4/3:ℝ)^i * pm n i = ∑ i ∈ s ∩ range (2*n+2), (4/3:ℝ)^i * pm n i := by
    symm
    refine sum_subset inter_subset_left ?_
    intro i hi hh
    simp [hi] at hh
    rw [pm_zero n i (by omega),mul_zero]
  refine le_trans (sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4/3) (h i hi)) (pm_nonneg _ _)) ?_
  rw [hs]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun i _ _ =>
    mul_nonneg (by positivity) (pm_nonneg _ _)

theorem pm_pair_tail (r p : ℕ) (s : Finset ℕ) (h : ∀ i ∈ s, 6*r ≤ 5*i) :
    ∑ i ∈ s, pm (2*(r+p)) i ≤ (99/100:ℝ)^r * (7/6:ℝ)^(2*p) := by
  let t := (6*r+4)/5
  have h' : ∀ i ∈ s, t ≤ i := fun i hi => by have := h i hi; unfold t; omega
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (4/3:ℝ)^t)
  refine (pm_tail _ _ s h').trans ?_
  rw [mul_add,pow_add,pow_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by positivity)
  rw [mul_pow, ← pow_mul ((7/6:ℝ)^2), ← pow_mul (4/3:ℝ), ← pow_mul (99/100:ℝ), mul_comm r 5,pow_mul ((7/6:ℝ)^2),pow_mul (99/100:ℝ)]
  have e : ((7/6:ℝ)^2)^5 ≤ (4/3:ℝ)^6 * (99/100:ℝ)^5 := by norm_num
  refine (pow_le_pow_left₀ (by positivity) e r).trans ?_
  rw [mul_pow,← pow_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (by unfold t; omega)

/-- Qualitative form of (4), sufficient to choose the successive black-run
    thresholds. Points above 6r/5 are charged in full. -/
theorem long_return_small (p : ℕ) (hp : 1 ≤ p) (ε : ℝ) (he : 0 < ε) :
    ∃ R : ℕ, 1 ≤ R ∧ ∃ n : ℕ, ∀ {m r : ℕ} {u : ℤ}, n ≤ r →
      ¬ (4 : ℤ) ∣ u → 1000 * |4 ^ r * u| ≤ 3 ^ m →
      ∀ s : Finset ℕ, (∀ i ∈ s, 5*i ≤ 6*r → eligible m r p R u i) →
        ∑ i ∈ s, pm (2*(r+p)) i < ε := by
  let B := ((4*(p+1)+1 : ℕ) : ℝ)
  have hB : 0 < B := by unfold B; positivity
  let δ := ε / (4 * B)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨n,hn⟩ := return_probability δ hd
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt hd
  have hR : 1 / ((j+1:ℕ):ℝ) < δ := by push_cast; exact hj
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 99/100)
    (by norm_num)).mul_const ((7/6:ℝ)^(2*p))
  rw [zero_mul] at ht
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 (ht.eventually
    (gt_mem_nhds (by positivity : 0 < ε/2)))
  refine ⟨j+1,by omega,max n N,?_⟩
  intro m r u hr hu hb s hs
  have h1 := hn (show n ≤ r by omega) hp (show 1 ≤ j+1 by omega) hu hb
    (s.filter (fun i => 5*i ≤ 6*r)) (fun i hi => hs i (mem_filter.mp hi).1 (mem_filter.mp hi).2)
  have h2 := (pm_pair_tail r p (s.filter (fun i => ¬ 5*i ≤ 6*r)) (by
    intro i hi; have := (mem_filter.mp hi).2; omega)).trans_lt (hN r (by omega))
  have h3 : B * (1 / ((j+1:ℕ):ℝ) + δ) ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left (add_le_add hR.le le_rfl) hB.le).trans_eq ?_
    unfold δ
    field_simp
    ring
  rw [← sum_filter_add_sum_filter_not s (fun i => 5*i ≤ 6*r)]
  exact (add_lt_add_of_le_of_lt (h1.trans h3) h2).trans_eq (by ring)

#print axioms long_return_small
end RelaxedCollatz.Hole35Light.Sparse.Coin
