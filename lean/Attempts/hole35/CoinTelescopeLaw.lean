import Attempts.hole35.CoinLimit
import Attempts.hole35.CoinTelescope
import Attempts.hole35.CoinBins

/-! Coin tables project across ternary precision. -/
namespace RelaxedCollatz.Hole35Light.Sparse.Coin
open Finset Filter Topology
noncomputable section

private theorem split_indicator {M a z : ℕ} (ha : a < M) (hz : z < M*3) :
    (if a = z%M then (1:ℝ) else 0) =
    (if a = z then 1 else 0) + (if a+M = z then 1 else 0) +
    (if a+M+M = z then 1 else 0) := by
  have e : z%M = z ∨ z%M+M = z ∨ z%M+M+M = z := by
    have v := Nat.mod_add_div z M
    have h : z/M < 3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    interval_cases t : z/M <;> omega
  have r := Nat.mod_lt z (by omega : 0 < M)
  split_ifs <;> first | norm_num; done | exfalso; omega

theorem point_split (w : Word) (m a : ℕ) (ha : a < 3^m) :
    point m w a = point (m+1) w a + point (m+1) w (a+3^m) +
      point (m+1) w (a+3^m+3^m) := by
  obtain ⟨z,hz,e,hu⟩ := one_bin w (m+1)
  rw [mem_range,pow_succ] at hz
  have p (x : ℕ) (hx : x < 3^m*3) :
      point (m+1) w x = if x = z then 1 else 0 := by
    unfold point
    exact if_congr ⟨hu x (by rw [mem_range,pow_succ]; exact hx),fun t => t.symm ▸ e⟩ rfl rfl
  have g := e.of_dvd (pow_dvd_pow 3 (Nat.le_succ m))
  have h : 2^w.length*a ≡ num w [MOD 3^m] ↔ a = z % 3^m := by
    constructor
    · intro t
      have eq := Nat.ModEq.cancel_left_of_coprime
        (show Nat.Coprime (3^m) (2^w.length) from (by decide : Nat.Coprime 3 2).pow _ _)
        (t.trans g.symm)
      simpa [Nat.ModEq,Nat.mod_eq_of_lt ha] using eq
    · intro t
      rw [t]
      exact ((Nat.mod_modEq _ _).mul_left _).trans g
  rw [p _ (by omega),p _ (by omega),p _ (by omega),point,if_congr h rfl rfl]
  exact split_indicator ha hz

theorem law_consistent (d : ℕ) : Consistent (law d) := by
  intro m a ha
  simp only [law,← add_div,← sum_add_distrib]
  exact congrArg (fun t : ℝ => t / 2^d) (sum_congr rfl fun w _ => point_split w m a ha)

theorem limit_consistent : Consistent limitLaw := by
  intro m a ha
  exact tendsto_nhds_unique (law_tendsto m a)
    ((((law_tendsto (m+1) a).add (law_tendsto (m+1) (a+3^m))).add
      (law_tendsto (m+1) (a+3^m+3^m))).congr'
      (Eventually.of_forall fun d => (law_consistent d m a ha).symm))

theorem limit_mass (m : ℕ) : ∑ a ∈ range (3^m), limitLaw m a = 1 := by
  apply tendsto_nhds_unique (tendsto_finsetSum (range (3^m)) fun a _ => law_tendsto m a)
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun d => (law_mass d m).symm)

theorem density_mass (m : ℕ) : ∑ a ∈ range (3^m), density m a = 3^m := by
  unfold density
  rw [← mul_sum,limit_mass,mul_one]

#print axioms limit_consistent
#print axioms density_mass
end
end RelaxedCollatz.Hole35Light.Sparse.Coin
