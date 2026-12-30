import Attempts.hole35.OrdinaryDecode

/-! Ordinary inverse words. The real offsets bound the number of words
that contribute at the same integer in any fixed input residue. -/
namespace RelaxedCollatz.Hole35Light.Sparse
open Finset

private theorem numerator_odd {w : OWord} (h : Valid w) (hne : w ≠ []) :
    numerator w % 2 = 1 := by
  cases w with
  | nil => contradiction
  | cons i w =>
    have h3 := (show 3 ≡ 1 [MOD 2] by decide).pow w.length
    have he : 2 ∣ 2^i * numerator w :=
      dvd_mul_of_dvd_left (dvd_pow_self _ h.cons.1.ne') _
    simp only [Nat.ModEq, one_pow] at h3
    rw [numerator]
    omega

private theorem exponent_le {i j u v : ℕ} (ho : u % 2 = 1)
    (h : 2^i*u = 2^j*v) : j ≤ i := by
  by_contra! lt
  have hdiv : 2^(i+1) ∣ 2^i*u := h.symm ▸ dvd_mul_of_dvd_left (pow_dvd_pow _ lt) _
  obtain ⟨t,ht⟩ := hdiv
  rw [pow_succ,mul_assoc] at ht
  have := Nat.eq_of_mul_eq_mul_left (by positivity) ht
  omega

theorem numerator_injective {v w : OWord} (hv : Valid v) (hw : Valid w)
    (hd : v.length = w.length) (hs : total v = total w)
    (hn : numerator v = numerator w) : v = w := by
  induction v generalizing w with
  | nil => exact (List.length_eq_zero_iff.mp hd.symm).symm
  | cons i v ih =>
    cases w with
    | nil => simp at hd
    | cons j w =>
      simp only [List.length_cons,Nat.succ.injEq] at hd
      rw [numerator,numerator,hd] at hn
      have h := Nat.add_right_cancel hn
      simp only [total,List.sum_cons] at hs
      by_cases e : v = []
      · rw [e] at hd
        rw [e,(List.length_eq_zero_iff.mp hd.symm).symm] at hs ⊢
        simp_all
      have ew : w ≠ [] := fun t => e (List.length_eq_zero_iff.mp (by simp [hd,t]))
      have eq := le_antisymm (exponent_le (numerator_odd hw.cons.2 ew) h.symm)
        (exponent_le (numerator_odd hv.cons.2 e) h)
      subst j
      rw [ih hv.cons.2 hw.cons.2 hd (Nat.add_left_cancel hs)
        (Nat.eq_of_mul_eq_mul_left (by positivity) h)]

theorem count_residue {S : Finset OWord} {z d s r Q : ℕ} {B : ℝ}
    (hB : 0 ≤ B) (hQ : 0 < Q) (y : OWord → ℤ)
    (h : ∀ w ∈ S, Valid w ∧ w.length = d ∧ total w = s ∧
      (numerator w : ℝ) ≤ 2^s*B ∧ (2:ℤ)^s*z = 3^d*y w + numerator w ∧ y w % (Q:ℤ) = r) :
    (S.card : ℝ)*(3^d/2^s) ≤ B/Q + 3^d/2^s := by
  by_cases he : S.Nonempty
  · let f := fun w => y w / (Q:ℤ)
    have hy (w) (hw : w ∈ S) : y w = (r:ℤ) + Q * f w := by
      rw [← (h w hw).2.2.2.2.2]
      exact (Int.emod_add_mul_ediv _ _).symm
    have eq (w) (hw : w ∈ S) :
        (2:ℤ)^s*z = 3^d*((r:ℤ)+Q*f w) + numerator w := by
      rw [← hy w hw]
      exact (h w hw).2.2.2.2.1
    obtain ⟨a, ha, hlo⟩ := S.exists_min_image f he
    obtain ⟨b, hb, hhi⟩ := S.exists_max_image f he
    have hc : S.card ≤ (Icc (f a) (f b)).card := by
      apply card_le_card_of_injOn f
      · exact fun w hw => mem_Icc.mpr ⟨hlo w hw, hhi w hw⟩
      intro v hv w hw hef
      apply numerator_injective (h v hv).1 (h w hw).1
        ((h v hv).2.1.trans (h w hw).2.1.symm)
        ((h v hv).2.2.1.trans (h w hw).2.2.1.symm)
      have ev := eq v hv
      rw [hef] at ev
      exact_mod_cast add_left_cancel (ev.symm.trans (eq w hw))
    rw [Int.card_Icc] at hc
    have hc' : (S.card : ℝ) + f a ≤ f b + 1 := by
      have := hlo b hb
      exact_mod_cast (show (S.card:ℤ) + f a ≤ f b + 1 by omega)
    have hreal (w) (hw : w ∈ S) :
        (2:ℝ)^s*z = 3^d*((r:ℝ)+Q*f w) + numerator w := by
      exact_mod_cast eq w hw
    have ha' := hreal a ha
    have hb' := hreal b hb
    have hmul := mul_le_mul_of_nonneg_left hc' (show (0:ℝ) ≤ 3^d*Q by positivity)
    field_simp
    linarith only [hmul,ha',hb',(h a ha).2.2.2.1,Nat.cast_nonneg (α := ℝ) (numerator b)]
  · rw [not_nonempty_iff_eq_empty.mp he, card_empty, Nat.cast_zero, zero_mul]
    positivity

#print axioms numerator_injective
#print axioms count_residue
end RelaxedCollatz.Hole35Light.Sparse
