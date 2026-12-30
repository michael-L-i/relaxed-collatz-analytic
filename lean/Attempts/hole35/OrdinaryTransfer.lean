import Attempts.hole35.OrdinaryPositive
import Attempts.hole35.OrdinaryExtend
import Attempts.hole35.OrdinaryProject

/-! Project from any higher precision. Only the selected words are counted. -/
namespace RelaxedCollatz.Hole35Light.Sparse
open Finset Filter
open scoped Classical

noncomputable def atoms (S : Finset OWord) (k a : ℕ) : ℝ :=
  3^k * ∑ w ∈ S, if Matches a w then (1:ℝ)/2^w.sum else 0

theorem project_lower (k l b : ℕ) (S : Finset OWord)
    (hs : ∀ v ∈ S, v.length = k+l ∧ Valid v)
    {δ : ℝ} (h : ∀ i : ℕ, δ ≤ atoms S (k+l) (b+3^k*i)) :
    ∃ T : Finset OWord,
      (∀ w ∈ T, w.length = k ∧ Valid w ∧ 2^total w * b ≡ numerator w [MOD 3^k]) ∧
      δ ≤ ∑ w ∈ T, (3:ℝ)^k / 2^w.sum := by
  let U := S.filter (fun w => Matches b (w.drop l))
  let f := fun w : OWord => w.drop l
  let T := U.image f
  refine ⟨T,?_,?_⟩
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    obtain ⟨g,t⟩ := mem_filter.mp hv
    obtain ⟨len,hv⟩ := hs v g
    have eq : (f v).length = k := by simp [f,len]
    refine ⟨eq,fun i hi => hv i (List.mem_of_mem_drop hi),?_⟩
    unfold Matches at t
    rw [← eq]
    exact t
  have le : ∑ v ∈ U, (1:ℝ)/2^v.sum ≤ ∑ w ∈ T, (1:ℝ)/2^w.sum := by
    have maps (v) (hv : v ∈ U) : f v ∈ T := mem_image_of_mem f hv
    rw [← sum_fiberwise_of_maps_to maps]
    refine sum_le_sum fun w _ => extensions_weight w (k+l) _ ?_
    intro v hv
    obtain ⟨h1,h2⟩ := mem_filter.mp hv
    obtain ⟨len,hv⟩ := hs v (mem_filter.mp h1).1
    exact ⟨len,hv,v.take l,by rw [← h2]; exact (List.take_append_drop l v).symm⟩
  have av := sum_le_sum (s := range (3^l)) fun i _ => h i
  unfold atoms at av
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum,pow_add] at av
  push_cast at av
  have p := project_mass b k l S (fun w hw => (hs w hw).1)
  rw [← sum_filter] at p
  have e : δ ≤ 3^k * ∑ w ∈ T, (1:ℝ)/2^w.sum := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 3^l by positivity)
    rw [← mul_assoc,mul_comm ((3:ℝ)^l) ((3:ℝ)^k)]
    exact av.trans (mul_le_mul_of_nonneg_left (p.trans le) (by positivity))
  simpa only [mul_sum,← mul_div_assoc,mul_one] using e

theorem cylinder_of_tables (g : ℕ → ℕ → ℝ) (q : ℕ → ℕ)
    (per : ∀ j a b, a ≡ b [MOD 3^q j] → g j a = g j b)
    {p : ℝ} (hp : 0 < p) (peak : ∃ᶠ j in atTop, ∃ y, p ≤ g j y)
    {e : ℕ → ℝ} (he : Summable e)
    (loss : ∀ᶠ j in atTop, ∀ a, g j a - g (j+1) a ≤ e j)
    (dom : ∀ k : ℕ, ∃ᶠ j in atTop, ∃ l : ℕ, ∃ S : Finset OWord,
      (∀ v ∈ S, v.length = k+l ∧ Valid v) ∧
      ∀ a, g j a ≤ atoms S (k+l) a + p/4) : CylinderMass := by
  obtain ⟨Q,y,hy⟩ := stable_residue 3 g q per hp peak he loss
  refine ⟨Q,y,p/4,by positivity,fun b _ _ hb _ => ⟨Q,fun k hk => ?_⟩⟩
  obtain ⟨j,⟨l,S,hS,hd⟩,hj⟩ := ((dom k).and_eventually hy).exists
  refine project_lower k l b S hS ?_
  intro i
  have h : b+3^k*i ≡ y [MOD 3^Q] := by
    apply Nat.ModEq.trans _ hb
    apply Nat.ModEq.of_dvd (pow_dvd_pow 3 hk)
    simp [Nat.ModEq]
  linarith only [hj _ h,hd (b+3^k*i)]

theorem ordinary_of_cylinder (h : CylinderMass) : OrdinaryLower := by
  obtain ⟨_,_,hl⟩ := lower_on_cylinder h
  exact ordinary_of_local hl

#print axioms project_lower
#print axioms cylinder_of_tables
#print axioms ordinary_of_cylinder
end RelaxedCollatz.Hole35Light.Sparse
