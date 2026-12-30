import Attempts.hole35.OrdinarySpacing

/-! Ordinary selected-block bound (3). Inverse updates may give negative
integers, so the residue count works with signed endpoints. -/
namespace RelaxedCollatz.Hole35Light.Sparse
open Finset
noncomputable section

def scale (d s : ℕ) : ℝ := 3^d / 2^s
def residue (Q : ℕ) (z : ℤ) := (z % (Q:ℤ)).toNat

theorem smooth_ordinary {S : Finset OWord} {C : Finset ℕ} {z d Q : ℕ} {B Ω : ℝ}
    (hB : 0 ≤ B) (hΩ : 0 ≤ Ω) (hQ : 0 < Q) (y : OWord → ℤ)
    (h : ∀ w ∈ S, Valid w ∧ w.length = d ∧ total w ∈ C ∧
      (numerator w : ℝ) ≤ 2^total w*B ∧ (2:ℤ)^total w*z = 3^d*y w + numerator w ∧
      scale d (total w) ≤ Ω) (u : ℕ → ℝ) :
    |∑ w ∈ S, scale d (total w) * u (residue Q (y w))| ≤
      C.card * ((B + Ω * Q) * ((∑ r ∈ range Q, |u r|) / Q)) := by
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← sum_fiberwise_of_maps_to (fun w hw => (h w hw).2.2.1)]
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro s _
  let A := S.filter fun w => total w = s
  have hres (w) (_ : w ∈ A) : residue Q (y w) ∈ range Q := by
    have := Int.emod_lt_of_pos (y w) (by omega : (0:ℤ) < Q)
    unfold residue; rw [mem_range]; omega
  rw [← sum_fiberwise_of_maps_to hres, Finset.sum_div, Finset.mul_sum]
  apply sum_le_sum
  intro r _
  let D := A.filter fun w => residue Q (y w) = r
  have hw (w) (hw : w ∈ D) : w ∈ S ∧ total w = s ∧ residue Q (y w) = r := by
    simp only [D, A, mem_filter] at hw
    exact ⟨hw.1.1, hw.1.2, hw.2⟩
  have hs : ∑ w ∈ D, |scale d (total w) * u (residue Q (y w))| =
      ∑ _w ∈ D, scale d s * |u r| := by
    apply sum_congr rfl
    intro w hmem
    rw [(hw w hmem).2.1, (hw w hmem).2.2, abs_mul,
      abs_of_pos (show 0 < scale d s by unfold scale; positivity)]
  rw [hs, sum_const, nsmul_eq_mul]
  by_cases he : D.Nonempty
  · have hc := count_residue (S := D) (s := s) (r := r) (d := d) (z := z)
      hB hQ y (by
        intro w hw'
        obtain ⟨hS, ht, hr⟩ := hw w hw'
        obtain ⟨v,l,_,b,f,_⟩ := h w hS
        rw [ht] at b f
        have := Int.emod_nonneg (y w) (by omega : (Q:ℤ) ≠ 0)
        unfold residue at hr
        exact ⟨v,l,ht,b,f,by omega⟩)
    obtain ⟨w, hmem⟩ := he
    have hh := (h w (hw w hmem).1).2.2.2.2.2
    rw [(hw w hmem).2.1] at hh
    have hb : (D.card:ℝ) * scale d s ≤ B/Q + Ω := hc.trans (add_le_add le_rfl hh)
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hb (abs_nonneg (u r))).trans_eq ?_
    field_simp
  · rw [not_nonempty_iff_eq_empty.mp he, card_empty, Nat.cast_zero, zero_mul]
    positivity

#print axioms smooth_ordinary
end
end RelaxedCollatz.Hole35Light.Sparse
