import Attempts.hole35.ReverseFourier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Trigonometric

noncomputable section
open Finset
/-! C-R72 §3. Pair cancellation and the adaptive charge bound (3).
    An exhausted state is represented by a nonwhite absorbing state.
    No independence of the colours is assumed. -/
namespace RelaxedCollatz.Hole35Light.ReverseFourier

def whiteCost : ℝ := Real.cos (Real.pi / 1000)

theorem cost_mem : whiteCost ∈ Set.Ico (0 : ℝ) 1 := by
  constructor
  · apply Real.cos_nonneg_of_mem_Icc
    constructor <;> linarith [Real.pi_pos]
  · unfold whiteCost
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := Real.pi / 1000)
      le_rfl (by linarith [Real.pi_pos]) (by positivity)

/-- Two equally likely offsets at total one, with θ = πa / 2^m. -/
def pairFactor (θ : ℝ) : ℂ :=
  (Complex.exp ((-8 * θ : ℝ) * Complex.I) + Complex.exp ((-10 * θ : ℝ) * Complex.I)) / 2

theorem pair_norm (θ : ℝ) : ‖pairFactor θ‖ = |Real.cos θ| := by
  have h : pairFactor θ = Complex.exp ((-9 * θ : ℝ) * Complex.I) *
      (Real.cos θ : ℂ) := by
    rw [pairFactor, Complex.ofReal_cos, Complex.cos, ← mul_div_assoc, mul_add,
      ← Complex.exp_add, ← Complex.exp_add]
    push_cast
    congr 3 <;> ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

theorem white_factor {θ : ℝ} (h : Real.pi / 1000 ≤ |θ|) (h' : |θ| ≤ Real.pi / 2) :
    ‖pairFactor θ‖ ≤ whiteCost := by
  rw [pair_norm, ← Real.cos_abs, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [abs_nonneg θ, Real.pi_pos], h'⟩)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) h

def ratio : ℝ := 1 - 2 / 9 * (1 - whiteCost)

theorem ratio_mem : ratio ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold ratio
  constructor <;> linarith [cost_mem.1, cost_mem.2]

def weight (w : Fin 5) : ℝ :=
  if w = 0 ∨ w = 4 then 1 / 9 else if w = 1 ∨ w = 3 then 2 / 9 else 3 / 9

def charge (white : Bool) (w : Fin 5) : ℝ :=
  if white && w == 1 then whiteCost else 1

theorem weight_nonneg (w : Fin 5) : 0 ≤ weight w := by
  unfold weight
  split_ifs <;> norm_num

theorem charge_mem (b : Bool) (w : Fin 5) : charge b w ∈ Set.Icc (0 : ℝ) 1 := by
  unfold charge
  split
  · exact ⟨cost_mem.1, cost_mem.2.le⟩
  · exact ⟨zero_le_one, le_rfl⟩

theorem mean_charge (b : Bool) :
    ∑ w, weight w * charge b w = if b then ratio else 1 := by
  cases b <;> norm_num [Fin.sum_univ_succ, weight, charge, ratio]; ring

variable {S : Type} (white : S → Bool) (step : S → Fin 5 → S)

/-- Expected product of charges over H updates on paths with at least K white visits. -/
def chargedTail : ℕ → ℕ → S → ℝ
  | 0, k, _ => if k = 0 then 1 else 0
  | h+1, k, x => ∑ w, weight w * charge (white x) w *
      chargedTail h (k - (white x).toNat) (step x w)

/-- C-R72 (3), directly by peeling off the first update. -/
theorem chargedTail_le (h k : ℕ) (x : S) : chargedTail white step h k x ≤ ratio ^ k := by
  induction h generalizing k x with
  | zero =>
    rw [chargedTail]
    split
    · subst k; simp
    · exact pow_nonneg ratio_mem.1.le _
  | succ h ih =>
    rw [chargedTail]
    refine (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (ih _ _)
      (mul_nonneg (weight_nonneg w) (charge_mem _ _).1)).trans ?_
    rw [← sum_mul, mean_charge]
    cases he : white x with
    | false => simp
    | true =>
      cases k with
      | zero => simpa using ratio_mem.2.le
      | succ k => simp [pow_succ', Bool.toNat]

/-- Probability that the terminal state satisfies P and fewer than k visits occurred. -/
def miss (P : S → Bool) : ℕ → ℕ → S → ℝ
  | 0, k, x => if P x && k != 0 then 1 else 0
  | h+1, k, x => ∑ w, weight w * miss P h (k - (white x).toNat) (step x w)

/-- Probability that the terminal state fails P. -/
def lost (P : S → Bool) : ℕ → S → ℝ
  | 0, x => if P x then 0 else 1
  | h+1, x => ∑ w, weight w * lost P h (step x w)

theorem miss_nonneg (P : S → Bool) (h k : ℕ) (x : S) :
    0 ≤ miss white step P h k x := by
  induction h generalizing k x with
  | zero => rw [miss]; split <;> norm_num
  | succ h ih =>
    rw [miss]
    exact sum_nonneg fun w _ => mul_nonneg (weight_nonneg w) (ih _ _)

theorem lost_nonneg (P : S → Bool) (h : ℕ) (x : S) :
    0 ≤ lost step P h x := by
  induction h generalizing x with
  | zero => rw [lost]; split <;> norm_num
  | succ h ih =>
    rw [lost]
    exact sum_nonneg fun w _ => mul_nonneg (weight_nonneg w) (ih _)

variable (F : S → ℝ)
    (renew : ∀ x, F x ≤ ∑ w, weight w * charge (white x) w * F (step x w))

include renew in
/-- Finite-horizon inequality. Use P for retaining at least m/10 bits.
    The two exceptional events need no independence. -/
theorem horizon_bound (P : S → Bool) {B M : ℝ} (hb : 0 ≤ B) (hm : 0 ≤ M)
    (good : ∀ x, P x → F x ≤ B) (all : ∀ x, F x ≤ M)
    (h k : ℕ) (x : S) :
    F x ≤ B * (ratio ^ k + miss white step P h k x) + M * lost step P h x := by
  suffices aux : ∀ h k x, F x ≤ B * (chargedTail white step h k x +
      miss white step P h k x) + M * lost step P h x from
    (aux h k x).trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (chargedTail_le _ _ _ _ _) le_rfl) hb) le_rfl)
  intro n
  induction n with
  | zero =>
    intro j y
    rw [miss, lost, chargedTail]
    cases hy : P y
    · simp
      split
      · simpa using (all y).trans (le_add_of_nonneg_left hb)
      · simpa using all y
    · by_cases hj : j = 0 <;> simpa [hj] using good y hy
  | succ n ih =>
    intro j y
    rw [miss, lost, chargedTail, mul_add, mul_sum, mul_sum, mul_sum,
      ← sum_add_distrib, ← sum_add_distrib]
    refine (renew y).trans (sum_le_sum fun w _ => ?_)
    have hw := weight_nonneg w
    have hc := charge_mem (white y) w
    refine (mul_le_mul_of_nonneg_left (ih (j - (white y).toNat) (step y w))
      (mul_nonneg hw hc.1)).trans ?_
    rw [mul_add B, mul_add, mul_add]
    refine add_le_add (add_le_add (le_of_eq (by ring)) ?_) ?_
    · calc
        _ ≤ weight w * 1 * (B * miss white step P n (j - (white y).toNat) (step y w)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc.2 hw)
            (mul_nonneg hb (miss_nonneg _ _ _ _ _ _))
        _ = _ := by ring
    · calc
        _ ≤ weight w * 1 * (M * lost step P n (step y w)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc.2 hw)
            (mul_nonneg hm (lost_nonneg _ _ _ _))
        _ = _ := by ring

include renew in
/-- Decay with a prescribed scale. For a frequency of initial precision n
    take S to consist of all states up to n bits (including exhaustion),
    scale x = max 1 (precision x)^A. A horizon may vary by state.
    No strict decrease in precision is required on a single update. -/
theorem scale_bound [Fintype S] (scale : S → ℝ) (hscale : ∀ x, 1 ≤ scale x)
    (hF : ∀ x, F x ≤ 1) {C : ℝ} (hc : 0 ≤ C)
    (cert : ∀ x, C < scale x → ∃ (P : S → Bool) (h k : ℕ) (L : ℝ),
      0 ≤ L ∧ (∀ y, P y → scale x ≤ L * scale y) ∧
      L * (ratio ^ k + miss white step P h k x) + scale x * lost step P h x < 1)
    (y : S) : scale y * F y ≤ C := by
  classical
  by_contra! hy
  obtain ⟨x, _, hx⟩ := exists_max_image univ (fun z => scale z * F z)
    ⟨y, mem_univ _⟩
  let M := scale x * F x
  have hmx : C < M := hy.trans_le (hx _ (mem_univ _))
  have hm : 0 < M := hc.trans_lt hmx
  have hs : 0 < scale x := zero_lt_one.trans_le (hscale _)
  have hg : ∀ z, scale z * F z ≤ M := fun z => hx _ (mem_univ _)
  have hall : ∀ z, F z ≤ M := by
    intro z
    rcases le_total (F z) 0 with hz | hz
    · exact hz.trans hm.le
    · exact (le_mul_of_one_le_left hz (hscale _)).trans (hg _)
  obtain ⟨P, h, k, L, hl, hp, hd⟩ := cert x (hmx.trans_le
    (mul_le_of_le_one_right hs.le (hF x)))
  have hb : 0 ≤ L * M / scale x := by positivity
  have hgood : ∀ z, P z → F z ≤ L * M / scale x := by
    intro z hz
    rcases le_total (F z) 0 with hh | hh
    · exact hh.trans hb
    · rw [le_div_iff₀ hs, mul_comm]
      calc
        _ ≤ L * scale z * F z := mul_le_mul_of_nonneg_right (hp _ hz) hh
        _ = L * (scale z * F z) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hg _) hl
  have he := horizon_bound white step F renew P hb hm.le hgood hall h k x
  apply lt_irrefl M
  calc
    M ≤ scale x * (L * M / scale x * (ratio ^ k + miss white step P h k x) +
        M * lost step P h x) := mul_le_mul_of_nonneg_left he hs.le
    _ = M * (L * (ratio ^ k + miss white step P h k x) +
        scale x * lost step P h x) := by field_simp
    _ < M := mul_lt_of_lt_one_right hm hd

/-- Conditioning on the pair totals produces a complex recurrence.
    Its exceptional total-one coefficient needs only be bounded at white states. -/
theorem norm_renew (f : S → ℂ) (z : S → Fin 5 → ℂ)
    (eqn : ∀ x, f x = ∑ w, (weight w : ℂ) * z x w * f (step x w))
    (bound : ∀ x w, ‖z x w‖ ≤ 1)
    (pair : ∀ x, white x → ∃ θ, Real.pi / 1000 ≤ |θ| ∧ |θ| ≤ Real.pi / 2 ∧
      z x 1 = pairFactor θ)
    (x : S) : ‖f x‖ ≤ ∑ w, weight w * charge (white x) w * ‖f (step x w)‖ := by
  rw [eqn x]
  refine (norm_sum_le _ _).trans (sum_le_sum fun w _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (weight_nonneg w)]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (weight_nonneg w))
    (norm_nonneg _)
  unfold charge
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨θ, hlo, hhi, hz⟩ := pair x h.1
    rw [h.2, hz]
    exact white_factor hlo hhi
  · exact bound _ _

#print axioms white_factor
#print axioms chargedTail_le
#print axioms horizon_bound
#print axioms scale_bound
#print axioms norm_renew
end RelaxedCollatz.Hole35Light.ReverseFourier
