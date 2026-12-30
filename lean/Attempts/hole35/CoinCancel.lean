import Attempts.hole35.Cancel

/-! Adaptive cancellation for pairs of fair bits in an ordinary inverse word. -/
noncomputable section
open Finset
namespace RelaxedCollatz.Hole35Light.Sparse.Coin
open ReverseFourier (whiteCost cost_mem white_factor pairFactor)

def ratio : ℝ := 1 - 1 / 2 * (1 - whiteCost)

theorem ratio_mem : ratio ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold ratio
  constructor <;> linarith [cost_mem.1, cost_mem.2]

def weight (w : Fin 3) : ℝ :=
  if w = 1 then 1 / 2 else 1 / 4

def charge (white : Bool) (w : Fin 3) : ℝ :=
  if white && w == 1 then whiteCost else 1

theorem weight_nonneg (w : Fin 3) : 0 ≤ weight w := by
  unfold weight
  split_ifs <;> norm_num

theorem charge_mem (b : Bool) (w : Fin 3) : charge b w ∈ Set.Icc (0 : ℝ) 1 := by
  unfold charge
  split
  · exact ⟨cost_mem.1, cost_mem.2.le⟩
  · exact ⟨zero_le_one, le_rfl⟩

theorem mean_charge (b : Bool) :
    ∑ w, weight w * charge b w = if b then ratio else 1 := by
  cases b <;> norm_num [Fin.sum_univ_succ, weight, charge, ratio]; ring

variable {S : Type} (white : S → Bool) (step : S → Fin 3 → S)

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

end RelaxedCollatz.Hole35Light.Sparse.Coin
end
