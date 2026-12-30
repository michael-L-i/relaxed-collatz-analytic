import Attempts.hole35.SparseBands
import Attempts.hole35.TreeBand

/-! C-R71 §5. One clean binary parent supplies positive density
    in every sufficiently high dyadic interval. -/
namespace RelaxedCollatz.Hole35Light.Sparse
open Finset
open scoped Classical
noncomputable section

theorem propagate {P : ℕ → Prop} (hp : Large P) (ht : Thin (defect P 2)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ L : ℕ, ∀ k : ℕ, L ≤ k →
      ε * (2:ℝ)^k ≤ (((Ico (2^k) (2*2^k)).filter P).card : ℝ) := by
  obtain ⟨δ,hd,h⟩ := bands hp
  obtain ⟨L,hL⟩ := clean_parent (by decide : 2 ≤ 2) ht hd
  obtain ⟨k,hk,hk'⟩ := h L
  obtain ⟨a,ha,_,hgood⟩ := hL (2^k) (hk.trans Nat.lt_two_pow_self.le) (by positivity)
    (by push_cast; exact hk')
  obtain ⟨lo,hi⟩ := mem_Ico.mp ha
  refine ⟨1/(2 * 2^k), by positivity, k, ?_⟩
  intro j hj
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hj
  let s := Ico (a*2^n) ((a+1)*2^n)
  have hsize : s.card = 2^n := by
    unfold s
    rw [Nat.card_Ico, add_mul, one_mul, Nat.add_sub_cancel_left]
  have major : 2^n ≤ 2 * (s.filter P).card := by
    have ht' := card_filter_add_card_filter_not (s := s) P
    have hu : 16 * (s.filter (fun z => ¬ P z)).card < 2^n := hgood n
    omega
  have hsub : s ⊆ Ico (2^(k+n)) (2*2^(k+n)) := by
    rw [pow_add, ← mul_assoc]
    exact Ico_subset_Ico (Nat.mul_le_mul_right _ lo) (Nat.mul_le_mul_right _ hi)
  calc
    _ = (2:ℝ)^n / 2 := by rw [pow_add]; field_simp
    _ ≤ ((s.filter P).card : ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
      exact_mod_cast major
    _ ≤ _ := by exact_mod_cast card_le_card (filter_subset_filter P hsub)

#print axioms propagate
end
end RelaxedCollatz.Hole35Light.Sparse
