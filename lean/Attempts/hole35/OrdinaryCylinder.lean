import Attempts.hole35.OrdinaryDepth
import Attempts.hole35.OrdinaryDecode
import Attempts.hole35.OrdinaryTail
import Attempts.hole35.OrdinarySteer

/-! From a lower density on a single ternary cylinder to the ordinary
predecessor bound. All sums in the remaining hypothesis are finite. -/
namespace RelaxedCollatz.Hole35Light.Sparse
open Finset

def CylinderMass : Prop :=
  ∃ q y : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ b : ℕ, 0 < b → b % 2 = 1 →
    b ≡ y [MOD 3^q] → (∀ d : ℕ, 0 < d → step^[d] b ≠ b) →
    ∃ L : ℕ, ∀ k : ℕ, L ≤ k → ∃ S : Finset OWord,
    (∀ w ∈ S, w.length = k ∧ Valid w ∧ 2^total w * b ≡ numerator w [MOD 3^k]) ∧
      δ ≤ ∑ w ∈ S, (3:ℝ)^k / 2^w.sum

theorem lower_on_cylinder (h : CylinderMass) : ∃ q y, LocalLower q y := by
  classical
  obtain ⟨q,y,δ,hd,h⟩ := h
  have hr : 0 < Real.log (2^20 : ℝ) := Real.log_pos (by norm_num)
  refine ⟨q,y,δ/2 / (2 * Real.log (2^20 : ℝ)),by positivity,?_⟩
  intro b hb ho hy hp
  obtain ⟨L,H⟩ := h b hb ho hy hp
  obtain ⟨J,hJ⟩ := truncated_weight hd
  let K := max L J
  choose A hA hmass using fun i : ℕ => H (K+i) (by unfold K; omega)
  let S (i : ℕ) := (A i).filter (fun w => w.sum ≤ 10*(K+i))
  have info (i : ℕ) (w : OWord) (hw : w ∈ S i) :
      w.length = K+i ∧ Valid w ∧ w.sum ≤ 10*(K+i) ∧
      ∃ x : ℕ, 0 < x ∧ Fits b w x := by
    obtain ⟨g,t⟩ := mem_filter.mp hw
    obtain ⟨l,v,r⟩ := hA i w g
    exact ⟨l,v,t,decode ho v (by rw [l]; exact r)⟩
  choose! z hz hf using fun i w hw => (info i w hw).2.2.2
  let T (i : ℕ) := (S i).image (z i)
  apply depth_sum (K := K) (δ := δ/2) (by positivity) T
  · intro i j hij
    apply disjoint_left.mpr
    intro x hi hj
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    obtain ⟨w,hw,e⟩ := mem_image.mp hj
    have u := info i v hv
    have t := info j w hw
    have eq := fits_unique ho hp u.2.1 t.2.1 (hf i v hv) (by rw [← e]; exact hf j w hw)
    rw [eq] at u
    exact hij (Nat.add_left_cancel (u.1.symm.trans t.1))
  · intro i x hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    have t := info i w hw
    refine ⟨hz i w hw,?_,fits_anc t.2.1 (hf i w hw)⟩
    exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < 3^w.length)).trans
      ((hf i w hw).bound.trans (Nat.mul_le_mul_right b
        (Nat.pow_le_pow_right (by decide) t.2.2.1)))
  · intro i
    have tr := hJ (K+i) (by unfold K; omega) (A i)
      (fun w hw => ⟨(hA i w hw).1,(hA i w hw).2.1⟩) (hmass i)
    unfold T
    rw [sum_image (fun v hv w hw e => fits_unique ho hp (info i v hv).2.1
      (info i w hw).2.1 (hf i v hv) (by rw [e]; exact hf i w hw))]
    refine (mul_le_mul_of_nonneg_left tr (by positivity : 0 ≤ (b:ℝ)⁻¹)).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro w hw
    have hpos := hz i w hw
    have g := (hf i w hw).bound
    rw [(info i w hw).1] at g
    rw [inv_mul_eq_div,← one_div]
    field_simp
    exact_mod_cast g

#print axioms lower_on_cylinder
end RelaxedCollatz.Hole35Light.Sparse
