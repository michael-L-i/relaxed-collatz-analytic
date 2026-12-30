import Attempts.hole35.MixDensity
import Attempts.hole35.SelectedPush

/-! Stationarity at every binary precision covering the selected word. -/
namespace RelaxedCollatz.Hole35Light.ReverseWord.Selected
open Finset Mix Filter
noncomputable section

theorem append_point {m : ℕ} {w : Word} (h : bits w ≤ m) (u : Word) (z : ℕ) :
    point m (u++w) z = if 2^bits w ∣ 3^w.length*z + num w then
      point (m-bits w) u ((3^w.length*z+num w)/2^bits w) else 0 := by
  split
  · rename_i hd
    obtain ⟨y,hy⟩ := hd
    have e : 3^(u ++ w).length*z + num (u ++ w) =
        2^bits w * (3^u.length * y + num u) := by
      rw [num_append,List.length_append,pow_add,← add_assoc,mul_assoc,← mul_add,hy]
      ring
    have r : 2^m = 2^bits w * 2^(m-bits w) := by rw [← pow_add,Nat.add_sub_of_le h]
    simp only [point,e,r,Nat.mul_dvd_mul_iff_left (by positivity : 0 < (2:ℕ)^bits w),hy,Nat.mul_div_cancel_left _
      (by positivity : 0 < (2:ℕ)^bits w),point]
  · rename_i hn
    exact ite_eq_right (fun e => hn (truncate_div h e))

def finiteDensity (l m a : ℕ) : ℝ := 2^m * law allWords id l m a

theorem finite_stationary (l m k z : ℕ) (h : 2*k ≤ m) :
    finiteDensity (l+k) m z =
      ∑ w ∈ allWords k, push w (finiteDensity l (m - bits w)) z := by
  rw [finiteDensity,law_full,full,sum_div,mul_sum]
  apply sum_congr rfl
  intro w hw
  have hs : bits w ≤ m := (bits_upper w).trans (by rw [all_len hw]; exact h)
  simp_rw [append_point hs]
  rw [push,grid]
  by_cases hd : 2^bits w ∣ 3^w.length*z + num w <;> simp only [hd,ite_true,ite_false]
  · rw [finiteDensity,law_as_group,group,slope,all_len hw,pow_add]
    have e : (2:ℝ)^m = 2^bits w * 2^(m-bits w) := by rw [← pow_add,Nat.add_sub_of_le hs]
    rw [e]
    field_simp
  · simp

theorem stationary (m k z : ℕ) (h : 2*k ≤ m) :
    density m z = ∑ w ∈ allWords k, push w (density (m - bits w)) z := by
  have hl : Tendsto (fun l => finiteDensity (l+k) m z) atTop (nhds (density m z)) :=
    ((law_tendsto m z).comp (tendsto_add_atTop_nat k)).const_mul _
  simp_rw [finite_stationary _ _ _ _ h] at hl
  apply tendsto_nhds_unique hl
  apply tendsto_finsetSum
  intro w _
  unfold push grid
  by_cases hd : 2^bits w ∣ 3^w.length*z + num w
  · simp only [ite_eq_left hd]
    exact ((law_tendsto _ _).const_mul _).const_mul _
  · simp only [ite_eq_right hd]
    exact tendsto_const_nhds

#print axioms stationary
end
end RelaxedCollatz.Hole35Light.ReverseWord.Selected
