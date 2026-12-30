import Attempts.hole35.OrdinaryDecode

/-! Ternary projection. Each word contributes to at most one lift,
and dropping its last inverse updates preserves the coarse residue. -/
namespace RelaxedCollatz.Hole35Light.Sparse

open Finset
open scoped Classical

def Matches (b : ℕ) (w : OWord) : Prop :=
  2^total w * b ≡ numerator w [MOD 3^w.length]

variable {b i j k l : ℕ} {w : OWord}

theorem Matches.tail (h : Matches b (i :: w)) : Matches b w := by
  unfold Matches at *
  rw [show total (i :: w) = i + total w by simp [total], pow_add, mul_assoc, numerator,
    List.length_cons, pow_succ] at h
  have t : 2^i * numerator w + 3^w.length ≡ 2^i * numerator w [MOD 3^w.length] := by
    unfold Nat.ModEq
    simp
  exact Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 2).pow _ _)
    ((h.of_dvd (dvd_mul_right _ 3)).trans t)

theorem Matches.drop (h : Matches b w) (l : ℕ) : Matches b (w.drop l) := by
  induction l generalizing w with
  | zero => simpa
  | succ l ih =>
    cases w with
    | nil => simpa
    | cons j w => exact ih h.tail

theorem Matches.project (hw : w.length = k + l) (h : Matches (b + 3 ^ k * i) w) :
    Matches b (w.drop l) := by
  have hc : b ≡ b + 3^k*i [MOD 3^(w.drop l).length] := by
    rw [List.length_drop, hw, Nat.add_sub_cancel]
    unfold Nat.ModEq
    simp
  exact (hc.mul_left _).trans (h.drop l)

theorem Matches.unique_lift (hw : w.length = k + l) (hi : i < 3 ^ l) (hj : j < 3 ^ l)
    (h : Matches (b + 3 ^ k * i) w) (g : Matches (b + 3 ^ k * j) w) : i = j := by
  unfold Matches at h g
  have e := Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 2).pow _ _)
    (h.trans g.symm)
  rw [hw,pow_add] at e
  have t : i ≡ j [MOD 3 ^ l] := Nat.ModEq.mul_left_cancel' (by positivity : 3^k ≠ 0)
    (Nat.ModEq.add_left_cancel (Nat.ModEq.refl b) e)
  unfold Nat.ModEq at t
  simpa only [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using t

theorem project_mass (b k l : ℕ) (S : Finset OWord) (h : ∀ w ∈ S, w.length = k + l) :
    (∑ i ∈ range (3 ^ l), ∑ w ∈ S, if Matches (b + 3 ^ k * i) w then (1:ℝ)/2^w.sum else 0) ≤
    ∑ w ∈ S, if Matches b (w.drop l) then (1:ℝ)/2^w.sum else 0 := by
  rw [sum_comm]
  apply sum_le_sum
  intro w hw
  by_cases hex : ∃ i ∈ range (3 ^ l), Matches (b + 3 ^ k * i) w
  · obtain ⟨i,hi,hm⟩ := hex
    rw [sum_eq_single_of_mem i hi, ite_eq_left hm, ite_eq_left (hm.project (h w hw))]
    intro j hj hne
    exact ite_eq_right (fun g => hne (Matches.unique_lift (h w hw) (mem_range.mp hj)
      (mem_range.mp hi) g hm))
  · rw [sum_eq_zero (fun i hi => ite_eq_right (fun g => hex ⟨i,hi,g⟩))]
    split <;> positivity

#print axioms project_mass
end RelaxedCollatz.Hole35Light.Sparse
