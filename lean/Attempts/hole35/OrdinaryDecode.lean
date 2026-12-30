import Attempts.hole35.SparseSwitch

/-! Ordinary precursor words for the harmonic predecessor estimate (§4).
The head of the list records the last inverse operation. -/
namespace RelaxedCollatz.Hole35Light.Sparse

abbrev OWord := List ℕ
def total : OWord → ℕ := List.sum
def numerator : OWord → ℕ
  | [] => 0
  | i :: w => 2^i * numerator w + 3^w.length

def Valid (w : OWord) : Prop := ∀ i ∈ w, 0 < i

def Fits (b : ℕ) (w : OWord) (x : ℕ) : Prop :=
  2^total w * b = 3^w.length * x + numerator w

variable {b x y i : ℕ} {v w : OWord}

theorem Valid.cons (h : Valid (i :: w)) : 0 < i ∧ Valid w :=
  ⟨h i (by simp), fun a ha => h a (by simp [ha])⟩

private theorem parent (hd : 2^total (i :: w) * b ≡ numerator (i :: w)
    [MOD 3^(i :: w).length]) : 2^total w * b ≡ numerator w [MOD 3^w.length] := by
  rw [show total (i :: w) = i + total w by simp [total], pow_add, mul_assoc, numerator,
    List.length_cons, pow_succ] at hd
  have h := hd.of_dvd (dvd_mul_right _ 3)
  have t : 2^i * numerator w + 3^w.length ≡ 2^i * numerator w [MOD 3^w.length] := by
    unfold Nat.ModEq
    simp
  exact Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 2).pow _ _) (h.trans t)

private theorem decomp (h : Fits b w y) :
    2^total (i :: w) * b = 3^w.length * (2^i * y) + 2^i * numerator w := by
  rw [show total (i :: w) = i + total w by simp [total], pow_add, mul_assoc, h]
  ring

private theorem digit_odd (hi : 0 < i) (h : 2^i * y = 3*x+1) : x % 2 = 1 := by
  have he : 2 ∣ 2^i * y := dvd_mul_of_dvd_left (dvd_pow_self 2 hi.ne') _
  rw [h] at he
  omega

private theorem decode_pos {b : ℕ} {w : OWord} (hb : 0 < b) (hw : Valid w)
    (hd : 2^total w * b ≡ numerator w [MOD 3^w.length]) : ∃ x : ℕ, 0 < x ∧ Fits b w x := by
  induction w with
  | nil => exact ⟨b, by omega, by simp [Fits,total,numerator]⟩
  | cons i w ih =>
    obtain ⟨hi,hw⟩ := hw.cons
    obtain ⟨y, hy, fy⟩ := ih hw (parent hd)
    rw [decomp fy, numerator, List.length_cons, pow_succ] at hd
    have lt : 0 < 2^i * y := by positivity
    have le : 2^i * numerator w + 3^w.length ≤ 3^w.length * (2^i * y) + 2^i * numerator w := by
      have := Nat.le_mul_of_pos_right (3^w.length) lt
      omega
    have h := (Nat.modEq_iff_dvd' le).mp hd.symm
    rw [show 3^w.length * (2^i * y) + 2^i * numerator w -
        (2^i * numerator w + 3^w.length) = 3^w.length * (2^i * y - 1) by
      rw [Nat.mul_sub,mul_one]; omega] at h
    obtain ⟨x,hx⟩ := h
    rw [mul_assoc] at hx
    have g := Nat.eq_of_mul_eq_mul_left (by positivity) hx
    have e : 2^i * y = 3*x+1 := by omega
    have ho := digit_odd hi e
    refine ⟨x,by omega,?_⟩
    unfold Fits
    rw [decomp fy,numerator,List.length_cons,pow_succ,e]
    ring

theorem decode (hb : b%2 = 1) (hw : Valid w)
    (hd : 2^total w * b ≡ numerator w [MOD 3^w.length]) : ∃ x : ℕ, 0 < x ∧ Fits b w x :=
  decode_pos (by omega) hw hd

theorem Fits.modEq (hf : Fits b w x) : 2^total w * b ≡ numerator w [MOD 3^w.length] := by
  unfold Fits at hf
  rw [hf]
  exact Nat.ModEq.modulus_mul_add

theorem Fits.bound (hf : Fits b w x) : 3^w.length * x ≤ 2^total w * b :=
  hf.symm ▸ Nat.le_add_right _ _

theorem Fits.peel (hw : Valid (i :: w)) (hf : Fits b (i :: w) x) :
    ∃ y : ℕ, Fits b w y ∧ 2^i*y = 3*x+1 := by
  have hp : 0 < b := by
    by_contra! hn
    unfold Fits at hf
    rw [Nat.eq_zero_of_le_zero hn,mul_zero,numerator] at hf
    have : 0 < 3^w.length := by positivity
    omega
  obtain ⟨y,_,fy⟩ := decode_pos hp hw.cons.2 (parent hf.modEq)
  refine ⟨y,fy,?_⟩
  unfold Fits at hf
  rw [decomp fy,numerator,List.length_cons,pow_succ] at hf
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 3^w.length by positivity)
  rw [mul_add,mul_one,← mul_assoc (3^w.length) 3 x]
  omega

theorem Fits.odd (hb : b%2 = 1) (hw : Valid w) (hf : Fits b w x) : x%2 = 1 := by
  cases w with
  | nil => simp [Fits,total,numerator] at hf; omega
  | cons i w =>
    obtain ⟨_,_,he⟩ := hf.peel hw
    exact digit_odd hw.cons.1 he

private theorem halves (i y : ℕ) : step^[i] (2^i*y) = y := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',mul_assoc,Function.iterate_succ_apply]
    have h (n : ℕ) : step (2*n) = n := by unfold step; split <;> omega
    rw [h,ih]

theorem fits_path (hw : Valid w) (hf : Fits b w x) :
    step^[w.length + total w] x = b := by
  induction w generalizing x with
  | nil => simp [Fits,total,numerator] at hf; simp [hf,total]
  | cons i w ih =>
    obtain ⟨y,fy,e⟩ := hf.peel hw
    have h : step x = 2^i * y := by
      have := digit_odd hw.cons.1 e
      unfold step; split <;> omega
    rw [show (i :: w).length + total (i :: w) = (w.length + total w + i) + 1 by
          simp [total]; omega,Function.iterate_succ_apply,h,Function.iterate_add_apply,halves]
    exact ih hw.cons.2 fy

theorem fits_anc (hw : Valid w) (hf : Fits b w x) : Anc b x := ⟨_,fits_path hw hf⟩

private theorem valuation_le {j z : ℕ} (hy : y % 2 = 1) (h : 2^i*y = 2^j*z) :
    j ≤ i := by
  by_contra! lt
  have d : 2^(i+1) ∣ 2^i*y := h.symm ▸ dvd_mul_of_dvd_left (pow_dvd_pow _ lt) _
  obtain ⟨m,hm⟩ := d
  rw [pow_succ,mul_assoc] at hm
  have := Nat.eq_of_mul_eq_mul_left (by positivity) hm
  omega

theorem fits_unique (hb : b%2 = 1) (hp : ∀ d : ℕ, 0 < d → step^[d] b ≠ b)
    (hv : Valid v) (hw : Valid w) (hf : Fits b v x) (hg : Fits b w x) : v = w := by
  have nil_case {v : OWord} {i : ℕ} (h : Valid (i :: v))
      (e : Fits b (i :: v) b) : False :=
    hp _ (by simp) (fits_path h e)
  induction v generalizing x w with
  | nil =>
    simp [Fits,total,numerator] at hf
    subst x
    cases w with
    | nil => rfl
    | cons i w => exact False.elim (nil_case hw hg)
  | cons i v ih =>
    cases w with
    | nil =>
      simp [Fits,total,numerator] at hg
      subst x
      exact False.elim (nil_case hv hf)
    | cons j w =>
      obtain ⟨y,fy,e⟩ := hf.peel hv
      obtain ⟨z,fz,g⟩ := hg.peel hw
      have h := e.trans g.symm
      have eq : i = j := le_antisymm (valuation_le (fz.odd hb hw.cons.2) h.symm)
        (valuation_le (fy.odd hb hv.cons.2) h)
      subst j
      have yz := Nat.eq_of_mul_eq_mul_left (by positivity) h
      subst z
      rw [ih hv.cons.2 hw.cons.2 fy fz]

#print axioms decode
#print axioms Fits.bound
#print axioms fits_anc
#print axioms fits_unique
end RelaxedCollatz.Hole35Light.Sparse
