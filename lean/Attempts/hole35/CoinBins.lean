import Attempts.hole35.CoinLaw

/-! Unique support and unit total mass for finite coin tables. -/
namespace RelaxedCollatz.Hole35Light.Sparse.Coin
open Finset
noncomputable section

theorem one_bin (w : Word) (m : ℕ) :
    ∃ a ∈ range (3^m), 2^w.length*a ≡ num w [MOD 3^m] ∧
      ∀ b ∈ range (3^m), 2^w.length*b ≡ num w [MOD 3^m] → b = a := by
  let M := 3^m
  let f := fun a => (2^w.length*a) % M
  have inj : Set.InjOn f ↑(range M) := by
    intro a ha b hb he
    have r : 2^w.length*a ≡ 2^w.length*b [MOD M] := he
    exact (Nat.ModEq.cancel_left_of_coprime
      (show Nat.Coprime M (2^w.length) from (by decide : Nat.Coprime 3 2).pow _ _) r).eq_of_lt_of_lt
        (mem_range.mp ha) (mem_range.mp hb)
  have g : (range M).image f = range M := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨a,_,rfl⟩ := mem_image.mp hz
      exact mem_range.mpr (Nat.mod_lt _ (by unfold M; positivity))
    · rw [card_image_of_injOn inj]
  obtain ⟨a,ha,e⟩ := mem_image.mp (show num w % M ∈ (range M).image f by
    rw [g,mem_range]; exact Nat.mod_lt _ (by unfold M; positivity))
  exact ⟨a,ha,e,fun b hb h => inj hb ha (Eq.trans h e.symm)⟩

theorem point_mass (m : ℕ) (w : Word) :
    ∑ a ∈ range (3^m), point m w a = 1 := by
  obtain ⟨a,ha,hd,hu⟩ := one_bin w m
  rw [sum_eq_single_of_mem a ha,point,ite_eq_left hd]
  exact fun b hb h => ite_eq_right fun g => h (hu b hb g)

theorem law_mass (d m : ℕ) : ∑ a ∈ range (3^m), law d m a = 1 := by
  unfold law
  rw [← sum_div,sum_comm]
  simp [point_mass,card_words]

#print axioms law_mass
end
end RelaxedCollatz.Hole35Light.Sparse.Coin
