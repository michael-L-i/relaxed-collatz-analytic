import Attempts.hole35.CoinWords
import Attempts.hole35.OrdinarySmooth

/-! The ternary residue multiplicity estimate for fixed-length coin strings. -/
namespace RelaxedCollatz.Hole35Light.Sparse.Coin
open Finset
noncomputable section

theorem count_residue {S : Finset Word} {z d s r Q : ℕ} {B : ℝ}
    (hB : 0 ≤ B) (hQ : 0 < Q) (y : Word → ℤ)
    (h : ∀ w ∈ S, w.length = d ∧ ones w = s ∧
      (num w : ℝ) ≤ 2^d*B ∧ (2:ℤ)^d*z = 3^s*y w + num w ∧ y w % (Q:ℤ) = r) :
    (S.card : ℝ)*(3^s/2^d) ≤ B/Q + 3^s/2^d := by
  by_cases he : S.Nonempty
  · let f := fun w => y w / (Q:ℤ)
    have hy (w) (hw : w ∈ S) : y w = (r:ℤ) + Q * f w := by
      rw [← (h w hw).2.2.2.2]
      exact (Int.emod_add_mul_ediv _ _).symm
    have eq (w) (hw : w ∈ S) :
        (2:ℤ)^d*z = 3^s*((r:ℤ)+Q*f w) + num w := by
      rw [← hy w hw]
      exact (h w hw).2.2.2.1
    obtain ⟨a, ha, hlo⟩ := S.exists_min_image f he
    obtain ⟨b, hb, hhi⟩ := S.exists_max_image f he
    have hc : S.card ≤ (Icc (f a) (f b)).card := by
      apply card_le_card_of_injOn f
      · exact fun w hw => mem_Icc.mpr ⟨hlo w hw, hhi w hw⟩
      intro v hv w hw hef
      apply inject
        ((h v hv).1.trans (h w hw).1.symm)
        ((h v hv).2.1.trans (h w hw).2.1.symm)
      have ev := eq v hv
      rw [hef] at ev
      exact_mod_cast add_left_cancel (ev.symm.trans (eq w hw))
    rw [Int.card_Icc] at hc
    have hc' : (S.card : ℝ) + f a ≤ f b + 1 := by
      have := hlo b hb
      exact_mod_cast (show (S.card:ℤ) + f a ≤ f b + 1 by omega)
    have hreal (w) (hw : w ∈ S) :
        (2:ℝ)^d*z = 3^s*((r:ℝ)+Q*f w) + num w := by
      exact_mod_cast eq w hw
    have ha' := hreal a ha
    have hb' := hreal b hb
    have hmul := mul_le_mul_of_nonneg_left hc' (show (0:ℝ) ≤ 3^s*Q by positivity)
    field_simp
    linarith only [hmul,ha',hb',(h a ha).2.2.1,Nat.cast_nonneg (α := ℝ) (num b)]
  · rw [not_nonempty_iff_eq_empty.mp he, card_empty, Nat.cast_zero, zero_mul]
    positivity

theorem smoothing {S : Finset Word} {C : Finset ℕ} {z d Q : ℕ} {B Ω : ℝ}
    (hB : 0 ≤ B) (hΩ : 0 ≤ Ω) (hQ : 0 < Q) (y : Word → ℤ)
    (h : ∀ w ∈ S, w.length = d ∧ ones w ∈ C ∧
      (num w : ℝ) ≤ 2^d*B ∧ (2:ℤ)^d*z = 3^ones w*y w + num w ∧
      scale (ones w) d ≤ Ω) (u : ℕ → ℝ) :
    |∑ w ∈ S, scale (ones w) d * u (residue Q (y w))| ≤
      C.card * ((B + Ω * Q) * ((∑ r ∈ range Q, |u r|) / Q)) := by
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← sum_fiberwise_of_maps_to (fun w hw => (h w hw).2.1)]
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro s _
  let A := S.filter fun w => ones w = s
  have hres (w) (_ : w ∈ A) : residue Q (y w) ∈ range Q := by
    have := Int.emod_lt_of_pos (y w) (by omega : (0:ℤ) < Q)
    unfold residue; rw [mem_range]; omega
  rw [← sum_fiberwise_of_maps_to hres, Finset.sum_div, Finset.mul_sum]
  apply sum_le_sum
  intro r _
  let D := A.filter fun w => residue Q (y w) = r
  have hw (w) (hw : w ∈ D) : w ∈ S ∧ ones w = s ∧ residue Q (y w) = r := by
    simp only [D, A, mem_filter] at hw
    exact ⟨hw.1.1, hw.1.2, hw.2⟩
  have hs : ∑ w ∈ D, |scale (ones w) d * u (residue Q (y w))| =
      ∑ _w ∈ D, scale s d * |u r| := by
    apply sum_congr rfl
    intro w hmem
    rw [(hw w hmem).2.1, (hw w hmem).2.2, abs_mul,
      abs_of_pos (show 0 < scale s d by unfold scale; positivity)]
  rw [hs, sum_const, nsmul_eq_mul]
  by_cases he : D.Nonempty
  · have hc := count_residue (S := D) (s := s) (r := r) (d := d) (z := z)
      hB hQ y (by
        intro w hw'
        obtain ⟨hS, ht, hr⟩ := hw w hw'
        obtain ⟨l,_,b,f,_⟩ := h w hS
        rw [ht] at f
        have := Int.emod_nonneg (y w) (by omega : (Q:ℤ) ≠ 0)
        unfold residue at hr
        exact ⟨l,ht,b,f,by omega⟩)
    obtain ⟨w, hmem⟩ := he
    have hh := (h w (hw w hmem).1).2.2.2.2
    rw [(hw w hmem).2.1] at hh
    have hb : (D.card:ℝ) * scale s d ≤ B/Q + Ω := hc.trans (add_le_add le_rfl hh)
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hb (abs_nonneg (u r))).trans_eq ?_
    field_simp
  · rw [not_nonempty_iff_eq_empty.mp he, card_empty, Nat.cast_zero, zero_mul]
    positivity

#print axioms smoothing
end
end RelaxedCollatz.Hole35Light.Sparse.Coin
