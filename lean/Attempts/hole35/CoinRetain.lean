import Attempts.hole35.CoinMoments

/-! Linear blocks with geometrically small rejection. -/
namespace RelaxedCollatz.Hole35Light.Sparse.Coin.Retain
open Finset Filter
noncomputable section

def b (j : ℕ) := 500*(1+j)
def d : ℕ → ℕ
  | 0 => 0
  | j+1 => b j + d j

def accepted (j : ℕ) := (words (b j)).filter (fun w => ones w ≤ 300*(j+1))
def Γ : ℕ → Finset Word
  | 0 => {[]}
  | j+1 => (accepted j ×ˢ Γ j).image (fun uw => uw.1 ++ uw.2)

theorem length {j : ℕ} {v : Word} (hv : v ∈ Γ j) : v.length = d j := by
  induction j generalizing v with
  | zero => simp [Γ] at hv; simp [hv,d]
  | succ j ih =>
    rw [Γ,mem_image] at hv
    obtain ⟨⟨u,w⟩,h,rfl⟩ := hv
    rw [mem_product] at h
    obtain ⟨hu,hw⟩ := h
    change (u ++ w).length = d (j+1)
    rw [accepted,mem_filter] at hu
    have eu : u.length = b j := (mem_words (d := b j) (w := u)).mp hu.1
    rw [List.length_append,eu,ih hw,d]

theorem split {j : ℕ} {v : Word} (hv : v ∈ Γ (j+1)) :
    ∃ u w : Word, v = u ++ w ∧ u.length = b j ∧ ones u ≤ 300*(j+1) ∧ w ∈ Γ j := by
  rw [Γ,mem_image] at hv
  obtain ⟨⟨u,w⟩,h,rfl⟩ := hv
  rw [mem_product,accepted,mem_filter] at h
  exact ⟨u,w,rfl,mem_words.mp h.1.1,h.1.2,h.2⟩

theorem depth (j : ℕ) : d j = 250*j*(j+1) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [d,ih,b]; ring

theorem join_inj (j : ℕ) :
    Set.InjOn (fun uw : Word × Word => uw.1 ++ uw.2) ↑(accepted j ×ˢ Γ j) := by
  rintro ⟨u,w⟩ hu ⟨v,z⟩ hv he
  simp only [mem_coe, mem_product, accepted, mem_filter] at hu hv
  change u ++ w = v ++ z at he
  have e : u.length = v.length := (mem_words.mp hu.1.1).trans (mem_words.mp hv.1.1).symm
  exact Prod.ext (List.append_inj he e).1 (List.append_inj he e).2


end
end RelaxedCollatz.Hole35Light.Sparse.Coin.Retain
