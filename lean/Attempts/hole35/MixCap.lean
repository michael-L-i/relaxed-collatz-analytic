import Attempts.hole35.MixGroups
import Attempts.hole35.ReverseSpacing
import Attempts.hole35.PairLimit

namespace RelaxedCollatz.Hole35Light.Mix
open Finset ReverseWord ReverseWord.Selected ReverseFourier
noncomputable section

theorem group_peak {m k s B : ℕ} {S : Finset Word}
    (hlen : ∀ w ∈ S, w.length = k) (hbits : ∀ w ∈ S, bits w = s)
    (hnum : ∀ w ∈ S, num w ≤ 2^m*B) (a : ℕ) :
    group m k S a ≤ ((B:ℝ)+1)/3^k := by
  let T := S.filter (fun w => 2^m ∣ 3^w.length*a + num w)
  have h : T.card ≤ (range (B+1)).card := by
    apply card_le_card_of_injOn (fun w => num w / 2^m)
    · intro w hw
      refine mem_range.mpr (Nat.lt_succ_of_le ?_)
      exact (Nat.div_le_div_right (hnum w (mem_filter.mp hw).1)).trans
        (by rw [Nat.mul_div_cancel_left _ (by positivity)])
    · intro v hv w hw he
      obtain ⟨hv,hvd⟩ := mem_filter.mp hv
      obtain ⟨hw,hwd⟩ := mem_filter.mp hw
      rw [hlen v hv] at hvd
      rw [hlen w hw] at hwd
      have e : Nat.ModEq (2^m) (3^k*a + num v) (3^k*a + num w) := by
        exact (Nat.mod_eq_zero_of_dvd hvd).trans (Nat.mod_eq_zero_of_dvd hwd).symm
      have er : num v % 2^m = num w % 2^m := Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) e
      apply numerator_injective ((hlen v hv).trans (hlen w hw).symm)
        ((hbits v hv).trans (hbits w hw).symm)
      exact (Nat.mod_add_div (num v) (2^m)).symm.trans
        ((congrArg₂ (· + ·) er (congrArg (2^m * ·) he)).trans (Nat.mod_add_div _ _))
  rw [card_range] at h
  unfold group point
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast h

theorem lifted {m : ℕ} {ξ : ℂ} (hξ : ξ^(2^m) = -1) (d : ℕ) :
    ∃ z : ℂ, z^(2^(m+1)) = 1 ∧ z^(2^m) = -1 ∧ (z^(3^d))⁻¹ = ξ := by
  have e : ξ^(2^(m+1)) = 1 := by rw [pow_succ,pow_mul,hξ]; norm_num
  obtain ⟨z,hz,_,h⟩ := root_lift e d
  refine ⟨z,hz,?_,h⟩
  rw [pow_succ,pow_mul] at hz
  apply (sq_eq_one_iff.mp hz).resolve_left
  intro g
  rw [← h,inv_pow,← pow_mul,mul_comm,pow_mul,g,one_pow,inv_one] at hξ
  norm_num at hξ


theorem group_bound {m k l s B : ℕ} {S : Finset Word} {P ε : ℝ}
    (hS : S ⊆ allWords k) (hbits : ∀ w ∈ S, bits w = s)
    (hnum : ∀ w ∈ S, num w ≤ 2^(m+1)*B)
    (hk : 2^(m+1) ≤ 3*3^k) (hs : s ≤ m)
    (hP : 0 ≤ P) (he : 0 ≤ ε) (hpeak : 3*((B:ℝ)+1) ≤ P^2)
    (decay : ∀ z : ℂ, z^(2^(m-s)) = -1 → ‖poly l z‖ ≤ ε) :
    deviation (2^m) (full (m+1) k l S) ≤ ε * P := by
  have hl : ∀ w ∈ S, w.length = k := fun _ hw => all_len (hS hw)
  apply transfer (g := group (m+1) k S) (by positivity) hP he
  · intro a _
    unfold group point
    positivity
  · rw [← pow_succ',group_mass,div_le_one (by positivity),← all_card]
    exact_mod_cast card_le_card hS
  · rw [← pow_succ']
    intro a _
    apply le_trans _ hpeak
    have hk' : (↑(2^(m+1):ℕ):ℝ) ≤ 3*3^k := by exact_mod_cast hk
    apply (mul_le_mul_of_nonneg_left (group_peak hl hbits hnum a) (by positivity)).trans
    apply (mul_le_mul_of_nonneg_right hk' (by positivity)).trans
    exact le_of_eq (by field_simp)
  · rw [← pow_succ']
    intro ξ hξ
    obtain ⟨z,hz,h,e⟩ := lifted hξ (l+k)
    rw [← e,factor hl hbits hz,norm_mul]
    exact mul_le_mul_of_nonneg_right (decay _ (by rw [← pow_mul,← pow_add,Nat.add_sub_of_le hs,h]))
      (norm_nonneg _)

#print axioms group_bound
end
end RelaxedCollatz.Hole35Light.Mix
