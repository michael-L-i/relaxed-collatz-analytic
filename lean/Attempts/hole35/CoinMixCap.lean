import Attempts.hole35.CoinMixGroups

/-! Peak and mixing bounds for one fixed count of ones. -/
namespace RelaxedCollatz.Hole35Light.Sparse.Coin
open Finset Mix
noncomputable section

theorem group_peak {m k s B : ℕ} {S : Finset Word}
    (hlen : ∀ w ∈ S, w.length = k) (hones : ∀ w ∈ S, ones w = s)
    (hnum : ∀ w ∈ S, num w ≤ 3^m*B) (a : ℕ) :
    group m k S a ≤ ((B:ℝ)+1)/2^k := by
  let T := S.filter (fun w => 2^w.length*a ≡ num w [MOD 3^m])
  have h : T.card ≤ (range (B+1)).card := by
    apply card_le_card_of_injOn (fun w => num w / 3^m)
    · intro w hw
      refine mem_range.mpr (Nat.lt_succ_of_le ?_)
      exact (Nat.div_le_div_right (hnum w (mem_filter.mp hw).1)).trans
        (by rw [Nat.mul_div_cancel_left _ (by positivity)])
    · intro v hv w hw he
      obtain ⟨hv,hvd⟩ := mem_filter.mp hv
      obtain ⟨hw,hwd⟩ := mem_filter.mp hw
      rw [hlen v hv] at hvd
      rw [hlen w hw] at hwd
      have er : num v % 3^m = num w % 3^m := hvd.symm.trans hwd
      apply inject ((hlen v hv).trans (hlen w hw).symm)
        ((hones v hv).trans (hones w hw).symm)
      exact (Nat.mod_add_div (num v) (3^m)).symm.trans
        ((congrArg₂ (· + ·) er (congrArg (3^m * ·) he)).trans (Nat.mod_add_div _ _))
  rw [card_range] at h
  unfold group point
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast h

theorem lifted {m : ℕ} {ξ : ℂ} (hξ : ξ^(3^(m+1)) = 1) (hne : ξ^(3^m) ≠ 1) (d : ℕ) :
    ∃ z : ℂ, z^(3^(m+1)) = 1 ∧ z^(3^m) ≠ 1 ∧ z^(2^d) = ξ := by
  obtain ⟨b,_,hb⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    ((by decide : Nat.Coprime 2 3).pow d (m+1)) (Nat.one_lt_pow (by omega) (by decide))
  have e : (ξ^b)^(2^d) = ξ := by
    rw [← pow_mul,mul_comm]
    conv_lhs => rw [← Nat.mod_add_div (2^d*b) (3^(m+1)),pow_add,pow_mul,hξ,one_pow,mul_one,hb,pow_one]
  refine ⟨ξ^b,by rw [← pow_mul,mul_comm,pow_mul,hξ,one_pow],?_,e⟩
  intro g
  apply hne
  rw [← e,← pow_mul,mul_comm,pow_mul,g,one_pow]

theorem group_bound {m k l s B : ℕ} {S : Finset Word} {P ε : ℝ}
    (hS : S ⊆ words k) (hones : ∀ w ∈ S, ones w = s)
    (hnum : ∀ w ∈ S, num w ≤ 3^(m+1)*B)
    (hk : 3^(m+1) ≤ 2*2^k) (hs : s ≤ m)
    (hP : 0 ≤ P) (he : 0 ≤ ε) (hpeak : 2*((B:ℝ)+1) ≤ P^2)
    (decay : ∀ z : ℂ, z^(3^(m-s+1)) = 1 → z^(3^(m-s)) ≠ 1 → ‖poly l z‖ ≤ ε) :
    deviation (3^m) (full (m+1) k l S) ≤ ε * P := by
  have hl : ∀ w ∈ S, w.length = k := fun _ hw => mem_words.mp (hS hw)
  apply transfer (g := group (m+1) k S) (by positivity) hP he
  · intro a _
    unfold group point
    positivity
  · rw [← pow_succ',group_mass,div_le_one (by positivity)]
    exact_mod_cast (card_le_card hS).trans_eq (card_words _)
  · rw [← pow_succ']
    intro a _
    apply le_trans _ hpeak
    have hk' : (↑(3^(m+1):ℕ):ℝ) ≤ 2*2^k := by exact_mod_cast hk
    apply (mul_le_mul_of_nonneg_left (group_peak hl hones hnum a) (by positivity)).trans
    apply (mul_le_mul_of_nonneg_right hk' (by positivity)).trans
    exact le_of_eq (by field_simp)
  · rw [← pow_succ']
    intro ξ hξ hn
    obtain ⟨z,hz,h,e⟩ := lifted hξ hn (l+k)
    rw [← e,factor hl hones hz,norm_mul]
    refine mul_le_mul_of_nonneg_right (decay _ ?_ ?_) (norm_nonneg _)
    · rw [← pow_mul,← pow_add,← add_assoc,Nat.add_sub_of_le hs,hz]
    · rw [← pow_mul,← pow_add,Nat.add_sub_of_le hs]
      exact h

#print axioms group_bound
end
end RelaxedCollatz.Hole35Light.Sparse.Coin
