import Attempts.hole35.CoinCertificate
import Attempts.hole35.CoinIncrement

/-! Uniform polynomial decay for all primitive ternary characters. -/
namespace RelaxedCollatz.Hole35Light.Sparse.Coin
open Filter Topology

private theorem even_bound {A : ℕ} {C : ℝ}
    (bound : ∀ (x : PairState) (m : ℕ), x.Exact m → 0 < m →
      x.value ≤ C / (m:ℝ)^A + 2^m * (9/16)^x.pairs)
    (d m : ℕ) {z : ℂ} (hz : z^(3^(m+1)) = 1) (hne : z^(3^m) ≠ 1)
    (u : ‖z‖ = 1) (hd : 2*(m+1) ≤ d) :
    ‖poly (2*d) z‖ ≤ C / ((m+1:ℕ):ℝ)^A + (81/128:ℝ)^(m+1) := by
  have ex : (PairState.mk d z u).Exact (m+1) := by
    refine ⟨hz, fun j hj he => hne ?_⟩
    change z^(3^j) = 1 at he
    obtain ⟨k,hk⟩ := pow_dvd_pow 3 (Nat.le_of_lt_succ hj)
    rw [hk,pow_mul,he,one_pow]
  apply (bound _ _ ex (by omega)).trans
  apply add_le_add le_rfl
  rw [show (81/128:ℝ) = 2*(9/16)^2 by norm_num,mul_pow,← pow_mul]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd) (by positivity)

theorem poly_decay (A : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (l m : ℕ) (z : ℂ), z^(3^(m+1)) = 1 → z^(3^m) ≠ 1 →
      4*(m+1) ≤ l → ‖poly l z‖ ≤ C / ((m+1:ℕ):ℝ)^A := by
  obtain ⟨C,hC,bound⟩ := PairState.decay A
  have th := (tendsto_pow_const_mul_const_pow_of_lt_one A
    (by norm_num : (0:ℝ) ≤ 81/128) (by norm_num)).const_mul 2
  obtain ⟨K,hK⟩ := th.bddAbove_range
  have nn : 0 ≤ K := le_trans (by positivity : (0:ℝ) ≤ 2 * ((1:ℝ)^A * (81/128)^1))
    (by simpa using hK (Set.mem_range_self 1))
  refine ⟨C+K,by linarith,fun l m z hz hne hl => ?_⟩
  have u : ‖z‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by positivity : 3^(m+1) ≠ 0)).mp
      (by rw [← norm_pow,hz,norm_one])
  have h : 2 * (81/128:ℝ)^(m+1) ≤ K / ((m+1:ℕ):ℝ)^A := by
    rw [le_div_iff₀ (by positivity),mul_assoc,mul_comm ((81/128:ℝ)^(m+1))]
    exact hK (Set.mem_range_self (m+1))
  rw [add_div]
  let d := l / 2
  have hd : 2*(m+1) ≤ d := by unfold d; omega
  rcases (show l = 2*d ∨ l = 2*d+1 by unfold d; omega) with e|e
  · rw [e]
    exact (even_bound bound d m hz hne u hd).trans
      (add_le_add le_rfl ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans h))

  · have hz' : (z^2)^(3^(m+1)) = 1 := by rw [← pow_mul,mul_comm,pow_mul,hz,one_pow]
    have hne' : (z^2)^(3^m) ≠ 1 := by
      intro g
      rw [← pow_mul,mul_comm,pow_mul] at g
      rw [pow_succ,pow_mul] at hz
      exact hne (by simpa only [pow_succ _ 2,g,one_mul] using hz)
    have ev := even_bound bound d m hz' hne' (by rw [norm_pow,u,one_pow]) hd
    have inc : ‖poly (2*d+1) z - poly (2*d) (z^2)‖ ≤ (81/128:ℝ)^(m+1) := by
      apply (poly_increment (2*d) (m+1) hz u).trans
      rw [show (81/128:ℝ) = 2*(3/4)^4 by norm_num,mul_pow,← pow_mul]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
    rw [e]
    linarith only [norm_sub_norm_le (poly (2*d+1) z) (poly (2*d) (z^2)),inc,ev,h]

#print axioms poly_decay
end RelaxedCollatz.Hole35Light.Sparse.Coin
