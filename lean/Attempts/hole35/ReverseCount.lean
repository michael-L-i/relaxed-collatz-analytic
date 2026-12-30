import Attempts.hole35.ReverseSteer

/-! C-R72 §6. Alternate levels avoid overlap due to one-bit overshoot. -/
namespace RelaxedCollatz.Hole35Light.ReverseWord
open Finset
noncomputable section

def Stopped (a B C N : ℕ) (w : Word) : Prop :=
  N ≤ bits w ∧ bits w ≤ N+1 ∧ w.length ≤ C*N ∧
  num w ≤ 3^w.length * B ∧ 2^bits w ∣ 3^w.length * a + num w

def WordBound : Prop :=
  ∃ Q y : ℕ, 2 ≤ Q ∧ ∀ a : ℕ, 0 < a → a%2^Q = y%2^Q →
    ∃ B C : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, Q ≤ N →
      ∃ S : Finset Word, (∀ w ∈ S, Stopped a B C N w) ∧
        δ ≤ ∑ w ∈ S, (2:ℝ)^N / 3^w.length

def endpoint (a : ℕ) (w : Word) := (3^w.length * a + num w) / 2^bits w

variable {a B C N : ℕ} {w : Word}
theorem fit (h : Stopped a B C N w) : Fits a w (endpoint a w) :=
  Nat.mul_div_cancel' h.2.2.2.2

theorem size (h : Stopped a B C N w) (ha : 0 < a) :
    0 < endpoint a w ∧ 2^N * endpoint a w ≤ 3^w.length * (a+B) := by
  have e := fit h
  unfold Fits at e
  constructor
  · by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh, mul_zero] at e
    have : 0 < 3^w.length * a := by positivity
    omega
  · calc
      _ ≤ 2^bits w * endpoint a w :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h.1)
      _ = _ := e
      _ ≤ _ := by rw [mul_add]; exact Nat.add_le_add_left h.2.2.2.1 _

theorem layer {S : Finset Word} (ha : 0 < a) (hp : Nonperiodic a)
    (h : ∀ w ∈ S, Stopped a B C N w) {δ : ℝ}
    (hl : δ ≤ ∑ w ∈ S, (2:ℝ)^N / 3^w.length) :
    δ / (a+B : ℝ) ≤ ∑ z ∈ S.image (endpoint a), (z:ℝ)⁻¹ := by
  rw [sum_image (fun v hv w hw e =>
    unique hp (fit (h v hv)) (by rw [e]; exact fit (h w hw)))]
  rw [div_le_iff₀ (by positivity), Finset.sum_mul]
  refine hl.trans (sum_le_sum fun w hw => ?_)
  obtain ⟨hz,he⟩ := size (h w hw) ha
  rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity),mul_comm (a+B : ℝ)]
  exact_mod_cast he

theorem logScale {K X : ℕ} (hk : 1 < K) (hx : K ≤ X) :
    Real.log X ≤ (Nat.log K X : ℝ) * (2 * Real.log K) := by
  have hK : (1:ℝ) < K := by exact_mod_cast hk
  have hX : 0 < X := by omega
  have h := Real.log_le_log (show (0:ℝ) < X by positivity)
    (show (X:ℝ) ≤ (K:ℝ)^(Nat.log K X).succ by
      exact_mod_cast (Nat.lt_pow_succ_log_self hk X).le)
  rw [Real.log_pow, Nat.cast_succ] at h
  have hL : (1:ℝ) ≤ Nat.log K X := by exact_mod_cast Nat.log_pos hk hx
  nlinarith [Real.log_pos hK]
end
end RelaxedCollatz.Hole35Light.ReverseWord
