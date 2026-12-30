import Attempts.hole35.CoinMixCap
import Attempts.hole35.CoinMoments

/-! Lost mass of rejected prefixes. -/

namespace RelaxedCollatz.Hole35Light.Sparse.Coin
open Finset Mix
noncomputable section

abbrev keep (k B t : ℕ) (w : Word) := ones w ≤ t ∧ num w ≤ 2^k*B

def discarded (k B t : ℕ) := (words k).filter (fun w => ¬ keep k B t w)

theorem discarded_mass (k B t : ℕ) (hb : 0 < B) :
    ((discarded k B t).card:ℝ) / 2^k ≤ (3/2:ℝ)^k/2^t + k/(B:ℝ) := by
  have pay (w : Word) : (if ¬ keep k B t w then (1:ℝ) else 0) ≤
      2^ones w / 2^t + (num w:ℝ) / (2^k*B) := by
    split
    · rename_i hn
      by_cases h : ones w ≤ t
      · have big : (2:ℝ)^k*B ≤ num w := by exact_mod_cast le_of_not_ge (fun e => hn ⟨h,e⟩)
        exact le_add_of_nonneg_of_le (by positivity) ((one_le_div (by positivity)).mpr big)
      · apply le_add_of_le_of_nonneg _ (by positivity)
        rw [one_le_div (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
    · positivity
  have h := sum_le_sum (s := words k) fun w _ => pay w
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,← sum_div,
    ← sum_div,ones_moment,show (1:ℝ)+2=3 by norm_num] at h
  have hn : (∑ w ∈ words k, (num w:ℝ)) ≤ k*(2^k*2^k) := by
    rw [← mul_pow,show (2:ℝ)*2=4 by norm_num]
    exact num_sum k
  refine (div_le_div_of_nonneg_right (h.trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right hn (by positivity)))) (by positivity)).trans ?_
  rw [div_pow]
  exact le_of_eq (by field_simp)

theorem deviation_le_mass {N : ℕ} {f : ℕ → ℝ} (hn : ∀ a, 0 ≤ f a) :
    deviation N f ≤ 2 * ∑ a ∈ range (3*N), f a := by
  rw [deviation,triple_sum,triple_sum,mul_sum]
  refine sum_le_sum fun a ha => ?_
  simp only [diff,Nat.add_mod_right,Nat.mod_eq_of_lt (mem_range.mp ha)]
  have aux {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
      |x - (x+y+z)/3| + |y - (x+y+z)/3| + |z - (x+y+z)/3| ≤ 2*(x+y+z) := by
    have p : 0 ≤ (x+y+z)/3 := by positivity
    have h (w : ℝ) (hw : 0 ≤ w) : |w - (x+y+z)/3| ≤ w+(x+y+z)/3 := by
      simpa [abs_of_nonneg hw,abs_of_nonneg p] using abs_sub w ((x+y+z)/3)
    linarith only [h x hx,h y hy,h z hz]
  exact aux (hn _) (hn _) (hn _)

theorem discarded_bound (m k l B t : ℕ) (hb : 0 < B) :
    deviation (3^m) (full (m+1) k l (discarded k B t)) ≤ 2*((3/2:ℝ)^k/2^t + k/(B:ℝ)) := by
  refine (deviation_le_mass (fun _ => by unfold full point; positivity)).trans ?_
  rw [← pow_succ',full_mass]
  exact mul_le_mul_of_nonneg_left (discarded_mass k B t hb) (by norm_num)

#print axioms discarded_bound
end
end RelaxedCollatz.Hole35Light.Sparse.Coin
