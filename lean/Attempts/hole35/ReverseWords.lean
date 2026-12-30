import Attempts.hole35.ReverseDensity

/-! C-R72 §6. The last digit of an inverse word is stored at the head.
    An integral endpoint recovers every intermediate integer. -/
namespace RelaxedCollatz.Hole35Light.ReverseWord

abbrev Word := List (Fin 3)

def bits : Word → ℕ
  | [] => 0
  | j :: w => bits w + j.val

def offset (j : Fin 3) : ℕ := if j.val = 2 then 0 else 1

def num : Word → ℕ
  | [] => 0
  | j :: w => 3 * num w + 2 ^ bits w * offset j

def Fits (x : ℕ) (w : Word) (y : ℕ) : Prop :=
  2 ^ bits w * y = 3 ^ w.length * x + num w

def digit (y : ℕ) : Fin 3 :=
  if y % 3 = 0 then 2 else if y % 3 = 1 then 0 else 1

theorem peel {x y : ℕ} {j : Fin 3} {w : Word} (h : Fits x (j :: w) y) :
    digit y = j ∧ Fits x w (reverseMap y) := by
  have eq : 2 ^ bits w * (2 ^ j.val * y) =
      3 * (3 ^ w.length * x + num w) + 2 ^ bits w * offset j := by
    unfold Fits at h
    rw [bits, pow_add, mul_assoc, List.length_cons, pow_succ, num] at h
    rw [h]; ring
  have hd : 2 ^ bits w ∣ 3 * (3 ^ w.length * x + num w) := by
    exact (Nat.dvd_add_iff_left (dvd_mul_right _ (offset j))).mpr
      (eq ▸ dvd_mul_right (2 ^ bits w) (2 ^ j.val * y))
  have cop : Nat.Coprime (2 ^ bits w) 3 := (by decide : Nat.Coprime 2 3).pow_left _
  obtain ⟨z, hz⟩ := cop.dvd_of_dvd_mul_left hd
  rw [hz, mul_left_comm 3, ← mul_add] at eq
  have hz' : 2 ^ j.val * y = 3 * z + offset j :=
    Nat.eq_of_mul_eq_mul_left (by positivity) eq
  have both : digit y = j ∧ reverseMap y = z := by
    unfold digit reverseMap
    fin_cases j <;> norm_num [offset] at hz' ⊢ <;> split_ifs <;> omega
  exact ⟨both.1, by unfold Fits; rw [both.2, hz]⟩

theorem iter {x y : ℕ} {w : Word} (h : Fits x w y) :
    reverseMap^[w.length] y = x := by
  induction w generalizing y with
  | nil => simpa [Fits, bits, num] using h
  | cons j w ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    exact ih (peel h).2

theorem unique_same_length {x y : ℕ} {v w : Word} (hv : Fits x v y)
    (hw : Fits x w y) (eq : v.length = w.length) : v = w := by
  induction v generalizing w y with
  | nil => exact (List.length_eq_zero_iff.mp eq.symm).symm
  | cons i v ih =>
    cases w with
    | nil => simp at eq
    | cons j w =>
      have hi := peel hv
      have hj := peel hw
      rw [← hi.1, ← hj.1, ih hi.2 hj.2 (by simpa using eq)]

def Nonperiodic (x : ℕ) : Prop := ∀ d : ℕ, 0 < d → reverseMap^[d] x ≠ x

theorem unique {x y : ℕ} {v w : Word} (hx : Nonperiodic x)
    (hv : Fits x v y) (hw : Fits x w y) : v = w := by
  have le : ∀ i j : ℕ, reverseMap^[i] y = x → reverseMap^[j] y = x → i ≤ j := by
    intro i j hi hj
    by_contra! h
    apply hx (i - j) (by omega)
    rw [← hj, ← Function.iterate_add_apply, Nat.sub_add_cancel h.le, hi, hj]
  exact unique_same_length hv hw (le_antisymm (le _ _ (iter hv) (iter hw))
    (le _ _ (iter hw) (iter hv)))

theorem at_most_two_levels {x y : ℕ} (hx : Nonperiodic x) {v w : Word}
    (hv : Fits x v y) (hw : Fits x w y) {M N : ℕ}
    (hm : M ≤ bits v ∧ bits v ≤ M + 1) (hn : N ≤ bits w ∧ bits w ≤ N + 1) :
    M ≤ N + 1 ∧ N ≤ M + 1 := by
  rw [unique hx hv hw] at hm
  omega

#print axioms peel
#print axioms iter
#print axioms unique
#print axioms at_most_two_levels
end RelaxedCollatz.Hole35Light.ReverseWord
