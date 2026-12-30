import Attempts.hole35.CoinLimit
import Attempts.hole35.CoinBundle

/-! Exact stationarity at finite ternary precision for the limiting law. -/
namespace RelaxedCollatz.Hole35Light.Sparse.Coin
open Finset Filter
noncomputable section

theorem append_point {m : ℕ} {w : Word} (h : ones w ≤ m) (u : Word) (z : ℕ) :
    point m (u++w) z = if (3:ℤ)^ones w ∣ raw w z then
      point (m-ones w) u (residue (3^(m-ones w)) (raw w z / 3^ones w)) else 0 := by
  split
  · rename_i hd
    obtain ⟨y,hy⟩ := hd
    have eq : raw (u++w) z = 3^ones w * raw u y := by rw [raw_append,hy,raw]; ring
    have r : (3:ℤ)^m = 3^ones w * 3^(m-ones w) := by rw [← pow_add,Nat.add_sub_of_le h]
    have e : raw u (residue (3^(m-ones w)) y) ≡ raw u y [ZMOD 3^(m-ones w)] :=
      ((residue_mod (m-ones w) y).mul_left ((2:ℤ)^u.length)).sub_right (num u)
    rw [hy,Int.mul_ediv_cancel_left _ (by positivity)]
    unfold point
    refine if_congr ?_ rfl rfl
    rw [← raw_dvd_iff,← raw_dvd_iff,eq,r,Int.mul_dvd_mul_iff_left (by positivity)]
    exact e.dvd_iff.symm
  · rename_i hn
    exact ite_eq_right (fun e => hn (raw_truncate
      (dvd_trans (pow_dvd_pow 3 h) (raw_dvd_iff.mpr e))))

def finiteDensity (l m a : ℕ) : ℝ := 3^m * law l m a

theorem finite_stationary (l m k z : ℕ) (h : k ≤ m) :
    finiteDensity (l+k) m z =
      ∑ w ∈ words k, push w (m - ones w) (finiteDensity l (m - ones w)) z := by
  rw [finiteDensity,law,append_sum,sum_div,mul_sum]
  apply sum_congr rfl
  intro w hw
  have hs : ones w ≤ m := (ones_le w).trans (by rw [mem_words.mp hw]; exact h)
  simp_rw [append_point hs]
  rw [push,pushZ]
  by_cases hd : (3:ℤ)^ones w ∣ raw w z <;> simp only [hd,ite_true,ite_false]
  · rw [finiteDensity,law,scale,mem_words.mp hw,pow_add]
    have e : (3:ℝ)^m = 3^ones w * 3^(m-ones w) := by rw [← pow_add,Nat.add_sub_of_le hs]
    rw [e]
    field_simp
  · simp

theorem stationary (m k z : ℕ) (h : k ≤ m) :
    density m z = ∑ w ∈ words k, push w (m - ones w) (density (m - ones w)) z := by
  have hl : Tendsto (fun l => finiteDensity (l+k) m z) atTop (nhds (density m z)) :=
    ((law_tendsto m z).comp (tendsto_add_atTop_nat k)).const_mul _
  simp_rw [finite_stationary _ _ _ _ h] at hl
  apply tendsto_nhds_unique hl
  apply tendsto_finsetSum
  intro w _
  unfold push pushZ
  by_cases hd : (3:ℤ)^ones w ∣ raw w z
  · simp only [ite_eq_left hd]
    exact ((law_tendsto _ _).const_mul _).const_mul _
  · simp only [ite_eq_right hd]
    exact tendsto_const_nhds

#print axioms stationary
end
end RelaxedCollatz.Hole35Light.Sparse.Coin
