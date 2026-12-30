import Attempts.hole35.CancelReturn
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-! Smoothing for the sum of independent uniform trits. Uses descent
    of squared mass rather than Fourier inversion or a local CLT.
    Qualitative convergence suffices for the choice of thresholds in §3. -/
namespace RelaxedCollatz.Hole35Light.ReverseFourier
noncomputable section
open Finset Filter

def shift (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => f i

def smooth (f : ℕ → ℝ) (i : ℕ) := (f i + shift f i + shift (shift f) i) / 3

def pm : ℕ → ℕ → ℝ
  | 0 => fun i => if i = 0 then 1 else 0
  | n+1 => smooth (pm n)

theorem pm_zero (n i : ℕ) (h : 2*n < i) : pm n i = 0 := by
  induction n generalizing i with
  | zero => simp [pm, show i ≠ 0 by omega]
  | succ n ih =>
    obtain ⟨j,rfl⟩ : ∃ j, i = j+2 := ⟨i-2, by omega⟩
    rw [pm, smooth, shift, shift, shift, ih _ (by omega), ih (j+1) (by omega), ih j (by omega)]
    norm_num

def variation (n : ℕ) := ∑ i ∈ range (2*n+2), |pm n i - shift (pm n) i|
def energy (n : ℕ) := ∑ i ∈ range (2*n+2), pm n i ^ 2

private theorem mass (g : ℝ → ℝ) (hg : g 0 = 0) (f : ℕ → ℝ) (N : ℕ)
    (h : ∀ i, N ≤ i → f i = 0) :
    ∑ i ∈ range (N+2), (g (f i) + g (shift f i) + g (shift (shift f) i)) =
      3 * ∑ i ∈ range N, g (f i) := by
  have hs (q : ℕ → ℝ) (n : ℕ) :
      ∑ i ∈ range (n+1), g (shift q i) = ∑ i ∈ range n, g (q i) := by
    rw [sum_range_succ']
    simp [shift, hg]
  rw [sum_add_distrib, sum_add_distrib, hs, hs, hs, sum_range_succ, sum_range_succ,
    h N le_rfl, h (N+1) (by omega), hg]
  ring

theorem energy_step (n : ℕ) :
    variation n ^ 2 ≤ ((2*n + 2 : ℕ) : ℝ) * (9 * (energy n - energy (n+1))) := by
  let f := pm n
  let N := 2*n+2
  have he : 9 * energy (n+1) + ∑ i ∈ range N, (f i - shift f i)^2 ≤ 9 * energy n := by
    have h := mass (fun x => x^2) (by norm_num) f N (fun i hi => pm_zero _ _ (by unfold N at hi; omega))
    change 9 * (∑ i ∈ range (N+2), smooth f i ^ 2) + _ ≤ 9 * ∑ i ∈ range N, f i ^ 2
    rw [show (9 : ℝ) = 3 * 3 by norm_num, mul_assoc 3 3 (∑ i ∈ range N, f i ^ 2), ← h]
    refine le_trans (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg
      (range_mono (show N ≤ N+2 by omega)) (fun _ _ _ => sq_nonneg _))) ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    unfold smooth
    nlinarith [sq_nonneg (f i - shift (shift f) i), sq_nonneg (shift f i - shift (shift f) i)]
  have h := sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1 : ℝ)) (fun i => |f i - shift f i|)
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, sq_abs] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith


theorem variation_step (n : ℕ) : variation (n+1) ≤ variation n := by
  let f := pm n
  let d := fun i => f i - shift f i
  let N := 2*n+2
  have hd : ∀ i, N ≤ i → d i = 0 := by
    intro i hi
    unfold N at hi
    cases i with
    | zero => omega
    | succ j =>
      unfold d f
      rw [shift, pm_zero n j (by omega), pm_zero n (j+1) (by omega), sub_zero]
  have h := mass (fun x => |x|) abs_zero d N hd
  change (∑ i ∈ range (N+2), |smooth f i - shift (smooth f) i|) ≤
    ∑ i ∈ range N, |d i|
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 3)
  rw [← h, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have e : 3 * (smooth f i - shift (smooth f) i) = d i + shift d i + shift (shift d) i := by
    cases i with
    | zero => simp [smooth, d, shift]; ring
    | succ i =>
      cases i <;> simp [smooth, d, shift] <;> ring
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 3), ← abs_mul, e]
  exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

theorem variation_small (ε : ℝ) (hε : 0 < ε) : ∃ n, variation n < ε := by
  by_contra! h
  have aux (n : ℕ) : ε ^ 2 * (1 / ((n:ℝ)+1)) ≤ 18 * (energy n - energy (n+1)) := by
    have e := (pow_le_pow_left₀ hε.le (h n) 2).trans (energy_step n)
    push_cast at e
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨m,hm⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually
    (eventually_gt_atTop (18 * energy 0 / ε^2))).exists
  have hs := sum_le_sum (s := range m) fun n _ => aux n
  rw [← mul_sum, ← mul_sum, sum_range_sub'] at hs
  have h0 : 0 ≤ energy m := sum_nonneg fun _ _ => sq_nonneg _
  have h1 := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp hm
  linarith

theorem variation_tends_to_zero : Tendsto variation atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n,hn⟩ := variation_small ε hε
  refine ⟨n,fun m hm => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ variation m from
    sum_nonneg fun _ _ => abs_nonneg _)]
  exact ((antitone_nat_of_succ_le variation_step) hm).trans_lt hn

theorem pm_nonneg (n i : ℕ) : 0 ≤ pm n i := by
  induction n generalizing i with
  | zero => simp only [pm]; split <;> norm_num
  | succ n ih =>
    have hs (j : ℕ) : 0 ≤ shift (pm n) j := by cases j <;> simp [shift,ih]
    have ht (j : ℕ) : 0 ≤ shift (shift (pm n)) j := by
      cases j with
      | zero => exact le_rfl
      | succ j => exact hs j
    rw [pm, smooth]
    exact div_nonneg (add_nonneg (add_nonneg (ih _) (hs _)) (ht _)) (by norm_num)

theorem pm_total (n : ℕ) : ∑ i ∈ range (2*n+2), pm n i = 1 := by
  induction n with
  | zero => norm_num [sum_range_succ, pm]
  | succ n ih =>
    have h := mass id rfl (pm n) (2*n+2) (fun i hi => pm_zero _ _ (by omega))
    simp only [id_eq, ih] at h
    rw [pm, show 2*(n+1)+2 = 2*n+2+2 by omega]
    unfold smooth
    rw [← sum_div, h]
    norm_num

private theorem pm_partial (n N : ℕ) : ∑ i ∈ range N, pm n i ≤ 1 := by
  rw [← pm_total n]
  rcases le_total N (2*n+2) with h | h
  · exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => pm_nonneg _ _)
  · exact (sum_subset (range_mono h) (by
      intro i _ hi; rw [mem_range] at hi; exact pm_zero n i (by omega))).symm.le

private theorem variation_partial (n N : ℕ) :
    ∑ j ∈ range N, |pm n (j+1) - pm n j| ≤ variation n := by
  let f := fun i => |pm n i - shift (pm n) i|
  have h : ∑ i ∈ range (N+1), f i ≤ variation n := by
    unfold variation
    rcases le_total (N+1) (2*n+2) with h | h
    · exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => abs_nonneg _)
    · exact (sum_subset (f:=f) (range_mono h) (by
        intro i _ hi; rw [mem_range] at hi
        obtain ⟨i,rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
        unfold f
        rw [shift, pm_zero n i (by omega), pm_zero n (i+1) (by omega), sub_zero, abs_zero])).symm.le
  rw [sum_range_succ'] at h
  exact (le_add_of_nonneg_right (show 0 ≤ f 0 from abs_nonneg _)).trans h

/-- After r+p pairs, long-return probability on d ≤ 3r is eventually
    at most (4(p+1)+1) times (1/R + ε), uniformly in the initial black
    state. The exceptional high-consumption tail is separate. -/
theorem return_probability (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∀ {m r p R : ℕ} {u : ℤ}, n ≤ r → 1 ≤ p → 1 ≤ R →
      ¬ (9 : ℤ) ∣ u → 1000 * |9 ^ r * u| ≤ 2 ^ m →
      ∀ s : Finset ℕ, (∀ i ∈ s, eligible m r p R u i) →
        ∑ i ∈ s, pm (2*(r+p)) i ≤ ((4 * (p+1) + 1 : ℕ) : ℝ) * (1 / R + ε) := by
  obtain ⟨n,hn⟩ := variation_small ε hε
  refine ⟨n, ?_⟩
  intro m r p R u hr hp hR hu hb s he
  refine (return_mass hp hR hu hb s he (pm (2*(r+p))) (pm_nonneg _) (pm_partial _ _)).trans ?_
  have hvar := (variation_partial (2*(r+p)) (m+R)).trans
    ((antitone_nat_of_succ_le variation_step) (show n ≤ 2*(r+p) by omega))
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hvar.trans hn.le)) (by positivity)

#print axioms variation_tends_to_zero
#print axioms return_probability
end
end RelaxedCollatz.Hole35Light.ReverseFourier
