import Attempts.hole35.OrdinaryTransfer

/-! Coin strings are stored with the innermost operation first.
Their affine action is (3^ones * x + num) / 2^length. -/
namespace RelaxedCollatz.Hole35Light.Sparse.Coin
open Finset

abbrev Word := List (Fin 2)
def ones : Word → ℕ
  | [] => 0
  | i :: w => ones w + i.val

def num : Word → ℕ
  | [] => 0
  | i :: w => 2 * num w + i.val * 3^ones w

def words : ℕ → Finset Word
  | 0 => {[]}
  | d+1 => (univ ×ˢ words d).image (fun iw => iw.1 :: iw.2)

theorem mem_words {w : Word} {d : ℕ} : w ∈ words d ↔ w.length = d := by
  induction d generalizing w with
  | zero => simp [words]
  | succ d ih => cases w <;> simp [words,ih]

theorem ones_le (w : Word) : ones w ≤ w.length := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [ones,List.length_cons]; omega

theorem ones_append (u w : Word) : ones (u++w) = ones w + ones u := by
  induction u <;> simp_all [ones,add_assoc]

theorem num_append (u w : Word) :
    num (u++w) = 2^u.length * num w + 3^ones w * num u := by
  induction u with
  | nil => simp [num]
  | cons i u ih =>
    rw [List.cons_append,num,ih,num,ones_append,List.length_cons,pow_succ,pow_add]
    ring

theorem inject {u w : Word} (l : u.length = w.length) (s : ones u = ones w)
    (e : num u = num w) : u = w := by
  induction u generalizing w with
  | nil => simpa using l.symm
  | cons i u ih =>
    cases w with
    | nil => simp at l
    | cons j w =>
      rw [num,num] at e
      rw [ones,ones] at s
      have a (v : Word) : 3^ones v % 2 = 1 := by
        simpa [Nat.ModEq] using (show 3 ≡ 1 [MOD 2] by decide).pow (ones v)
      have ij : i = j := by
        have au := a u
        have aw := a w
        fin_cases i <;> fin_cases j <;> norm_num at e ⊢ <;> omega
      subst j
      have h : ones u = ones w := by omega
      rw [h] at e
      rw [ih (by simpa using l) h (by omega)]

theorem sum_words {M : Type*} [AddCommMonoid M] (d : ℕ) (f : Word → M) :
    ∑ w ∈ words (d+1), f w = ∑ w ∈ words d, (f (0::w) + f (1::w)) := by
  rw [words,sum_image]
  · rw [sum_product,sum_comm]
    simp [Fin.sum_univ_succ]
  · rintro ⟨i,u⟩ _ ⟨j,v⟩ _ h
    simpa using h

theorem card_words (d : ℕ) : (words d).card = 2^d := by
  induction d with
  | zero => simp [words]
  | succ d ih =>
    have e := sum_words d (fun _ => (1:ℕ))
    simpa [ih,pow_succ] using e

#print axioms inject
end RelaxedCollatz.Hole35Light.Sparse.Coin
