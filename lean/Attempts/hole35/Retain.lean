import Attempts.hole35.ReverseMass

/-! Linear blocks with geometrically small rejection. -/
namespace RelaxedCollatz.Hole35Light.ReverseWord.Selected.Retain
open Finset Filter
noncomputable section

def b (j : ℕ) := 64*(1+j)
def d : ℕ → ℕ
  | 0 => 0
  | j+1 => b j + d j

def ok (j : ℕ) (w : Word) := 32*(j+1) ≤ bits w ∧ bits w ≤ 96*(j+1)
instance (j : ℕ) (w : Word) : Decidable (ok j w) := by unfold ok; infer_instance
def accepted (j : ℕ) := (allWords (b j)).filter (ok j)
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
    have eu : u.length = b j := all_len (d := b j) (w := u) hu.1
    rw [List.length_append,eu,ih hw,d]

end
end RelaxedCollatz.Hole35Light.ReverseWord.Selected.Retain
