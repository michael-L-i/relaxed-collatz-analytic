import Attempts.hole35.MixScales
import Attempts.hole35.MixTelescopeLaw
import Attempts.hole35.PairDecay

/-! Arbitrary inverse powers for the mean variation of the reverse tables. -/
namespace RelaxedCollatz.Hole35Light.Mix
open Filter ReverseWord ReverseWord.Selected ReverseFourier
noncomputable section

theorem tail_decay (A : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m ≥ 20, ∀ l ≥ 2*(m+1), ∀ s ≤ cutoff (m+1),
      ∀ z : ℂ, z^(2^(m-s)) = -1 → ‖poly l z‖ ≤ K/((m+1:ℕ):ℝ)^A := by
  obtain ⟨C,hC,h⟩ := poly_decay A
  refine ⟨C*20^A, by positivity, fun m hm l hl s hs z hz => ?_⟩
  apply (h l (m-s) z hz (by omega)).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  unfold cutoff at hs
  exact_mod_cast (show m+1 ≤ 20*(m-s+1) by omega)

theorem finite_power (A : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ L : ℕ, ∀ m ≥ L, ∀ d ≥ 3*(m+1),
      deviation (2^m) (law allWords id d (m+1)) ≤ K/(m:ℝ)^A := by
  obtain ⟨K,hK,h⟩ := tail_decay (A+A+1)
  obtain ⟨L,hL⟩ := cost_threshold A
  refine ⟨3*K+2,by positivity,L+20,fun m hm d hd => ?_⟩
  let n := m+1
  have hp : 0 < m := by omega
  have hn : 0 < n := by omega
  obtain ⟨hk,hk',hk''⟩ := depth_bounds n
  let l := d - depth n
  have hl : 2*n ≤ l := by unfold l; unfold n at *; omega
  have ht : cutoff n ≤ m := by unfold cutoff n; omega
  have hp' : 3*((↑(n^A:ℕ):ℝ)+1) ≤ (3*(n:ℝ)^A)^2 := by
    push_cast
    have u : (1:ℝ) ≤ (n:ℝ)^A := one_le_pow₀ (by exact_mod_cast hn)
    nlinarith [sq_nonneg ((n:ℝ)^A-1)]
  have e := finite_bound (m:=m) hk hk' ht (pow_pos hn A) (by positivity)
    (by positivity : 0 ≤ K/(n:ℝ)^(A+A+1)) hp' (h m (by omega) l hl)
  rw [show l+depth n=d by unfold l; omega,Nat.cast_pow] at e
  apply e.trans
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity : 0 ≤ 3*K+2) (by positivity)
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (show m ≤ n by omega)) A))
  rw [add_div]
  apply add_le_add
  · have et : (cutoff n:ℝ)+1 ≤ n := by exact_mod_cast (show cutoff n + 1 ≤ n by omega)
    apply (mul_le_mul_of_nonneg_right et (by positivity)).trans
    rw [pow_add,pow_add,pow_one]
    exact le_of_eq (by field_simp)
  · have r := hL n (by omega)
    exact (add_le_add r le_rfl).trans_eq (by ring)

#print axioms finite_power


theorem deviation_tendsto (m : ℕ) :
    Tendsto (fun d => deviation (2^m) (law allWords id d (m+1))) atTop
      (nhds (deviation (2^m) (limitLaw (m+1)))) := by
  apply tendsto_finsetSum
  intro a _
  exact ((law_tendsto (m+1) a).sub (((law_tendsto (m+1) (a%2^m)).add
    (law_tendsto (m+1) (a%2^m+2^m))).div_const 2)).abs

theorem mean_mixing (A : ℕ) :
    ∃ L : ℕ, ∀ n l : ℕ, L ≤ l → l ≤ n → distance limitLaw l n ≤ 1/(l:ℝ)^A := by
  obtain ⟨K,hK,L,h⟩ := finite_power (A+1+2)
  have dev (m : ℕ) (hm : L ≤ m) :
      deviation (2^m) (limitLaw (m+1)) ≤ K/(m:ℝ)^(A+1+2) :=
    le_of_tendsto (deviation_tendsto m) (eventually_atTop.2 ⟨3*(m+1),h m hm⟩)
  obtain ⟨M,hM⟩ := exists_nat_gt (2*K)
  refine ⟨L+M+1, fun n l hl hn => ?_⟩
  have hp : 1 ≤ l := by omega
  apply (telescope limit_consistent hK dev hp (by omega) hn).trans
  rw [pow_succ,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm (2*K)]
  exact mul_le_mul_of_nonneg_left (hM.le.trans (Nat.cast_le.mpr (by omega))) (by positivity)

#print axioms mean_mixing
end
end RelaxedCollatz.Hole35Light.Mix
