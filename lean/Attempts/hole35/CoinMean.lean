import Attempts.hole35.CoinMixPower
import Attempts.hole35.CoinTelescopeLaw

namespace RelaxedCollatz.Hole35Light.Sparse.Coin
open Finset Filter Topology
noncomputable section

theorem deviation_tendsto (m : ℕ) :
    Tendsto (fun d => deviation (3^m) (law d (m+1))) atTop
      (nhds (deviation (3^m) (limitLaw (m+1)))) := by
  apply tendsto_finsetSum
  intro a _
  exact ((law_tendsto (m+1) a).sub ((((law_tendsto (m+1) (a%3^m)).add
    (law_tendsto (m+1) (a%3^m+3^m))).add
    (law_tendsto (m+1) (a%3^m+3^m+3^m))).div_const 3)).abs

theorem mean_mixing (A : ℕ) :
    ∃ L : ℕ, ∀ n l : ℕ, L ≤ l → l ≤ n → distance limitLaw l n ≤ 1/(l:ℝ)^A := by
  obtain ⟨K,hK,L,h⟩ := finite_power (A+1+2)
  have dev (m : ℕ) (hm : L ≤ m) :
      deviation (3^m) (limitLaw (m+1)) ≤ K/(m:ℝ)^(A+1+2) :=
    le_of_tendsto (deviation_tendsto m) (eventually_atTop.2 ⟨6*(m+1),h m hm⟩)
  obtain ⟨M,hM⟩ := exists_nat_gt (2*K)
  refine ⟨L+M+1, fun n l hl hn => ?_⟩
  have hp : 1 ≤ l := by omega
  apply (telescope limit_consistent hK dev hp (by omega) hn).trans
  rw [pow_succ,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm (2*K)]
  exact mul_le_mul_of_nonneg_left (hM.le.trans (Nat.cast_le.mpr (by omega))) (by positivity)

theorem density_distance {l n : ℕ} (h : l ≤ n) :
    (∑ a ∈ range (3^n), |density l a - density n a|)/3^n = distance limitLaw l n := by
  rw [sum_div,distance]
  apply sum_congr rfl
  intro a _
  rw [abs_sub_comm,← abs_of_pos (by positivity : (0:ℝ)<3^n),← abs_div,
    sub_div,density,density,limit_period l a (a%3^l) (by simp [Nat.ModEq])]
  have e : (3:ℝ)^n = 3^l * 3^(n-l) := by rw [← pow_add,Nat.add_sub_of_le h]
  rw [e]
  congr 1
  field_simp

#print axioms mean_mixing
#print axioms density_distance
end
end RelaxedCollatz.Hole35Light.Sparse.Coin
