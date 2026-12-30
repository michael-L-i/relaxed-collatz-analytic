import Attempts.hole35.CoinMixScales
import Attempts.hole35.CoinMixFinite
import Attempts.hole35.CoinDecay

/-! Arbitrary inverse powers for the mean variation of the ternary tables. -/
namespace RelaxedCollatz.Hole35Light.Sparse.Coin
open Filter
noncomputable section

theorem tail_decay (A : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m ≥ 40, ∀ l ≥ 4*(m+1), ∀ s ≤ cutoff (m+1),
      ∀ z : ℂ, z^(3^(m-s+1)) = 1 → z^(3^(m-s)) ≠ 1 → ‖poly l z‖ ≤ K/((m+1:ℕ):ℝ)^A := by
  obtain ⟨C,hC,h⟩ := poly_decay A
  refine ⟨C*40^A, by positivity, fun m hm l hl s hs z hz hne => ?_⟩
  apply (h l (m-s) z hz hne (by omega)).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  unfold cutoff at hs
  exact_mod_cast (show m+1 ≤ 40*(m-s+1) by omega)

theorem finite_power (A : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ L : ℕ, ∀ m ≥ L, ∀ d ≥ 6*(m+1),
      deviation (3^m) (law d (m+1)) ≤ K/(m:ℝ)^A := by
  obtain ⟨K,hK,h⟩ := tail_decay (A+(A+1)+1)
  obtain ⟨L,hL⟩ := cost_threshold A
  refine ⟨3*K+6,by positivity,L+40,fun m hm d hd => ?_⟩
  let n := m+1
  have hp : 0 < m := by omega
  have hn : 0 < n := by omega
  obtain ⟨hk,hk',hk''⟩ := depth_bounds n
  let l := d - depth n
  have hl : 4*n ≤ l := by unfold l; unfold n at *; omega
  have ht : cutoff n ≤ m := by unfold cutoff n; omega
  have hp' : 2*((↑(n^(A+1):ℕ):ℝ)+1) ≤ (3*(n:ℝ)^(A+1))^2 := by
    push_cast
    have u : (1:ℝ) ≤ (n:ℝ)^(A+1) := one_le_pow₀ (by exact_mod_cast hn)
    nlinarith [sq_nonneg ((n:ℝ)^(A+1)-1)]
  have e := finite_bound (m:=m) hk hk' ht (pow_pos hn (A+1)) (by positivity)
    (by positivity : 0 ≤ K/(n:ℝ)^(A+(A+1)+1)) hp' (h m (by omega) l hl)
  rw [show l+depth n=d by unfold l; omega,Nat.cast_pow] at e
  apply e.trans
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity : 0 ≤ 3*K+6) (by positivity)
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (show m ≤ n by omega)) A))
  rw [add_div]
  apply add_le_add
  · have et : (cutoff n:ℝ)+1 ≤ n := by exact_mod_cast (show cutoff n + 1 ≤ n by omega)
    apply (mul_le_mul_of_nonneg_right et (by positivity)).trans
    rw [pow_add,pow_add,pow_one]
    exact le_of_eq (by field_simp)
  · have r := hL n (by omega)
    have j : (depth n:ℝ)/(n:ℝ)^(A+1) ≤ 2/(n:ℝ)^A := by
      rw [pow_succ,div_le_div_iff₀ (by positivity) (by positivity),← mul_assoc,mul_comm (2:ℝ),mul_assoc,
        mul_comm ((n:ℝ)^A)]
      have e : (depth n:ℝ) ≤ 2*n := by exact_mod_cast (show depth n ≤ 2*n by omega)
      nlinarith only [mul_le_mul_of_nonneg_right e (by positivity : (0:ℝ) ≤ (n:ℝ)^A)]
    exact (mul_le_mul_of_nonneg_left (add_le_add r j) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

#print axioms finite_power
end
end RelaxedCollatz.Hole35Light.Sparse.Coin
