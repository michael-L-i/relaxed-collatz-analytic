import Attempts.hole35.TreePropagate
import Attempts.hole35.Overlap
import Attempts.hole35.PowerRatio
import Attempts.hole35.SparseChildren

/-! Finite replacement for the irrational rotation argument of C-R71 §5. -/
namespace RelaxedCollatz.Hole35Light.Sparse
open Finset
open scoped Classical

theorem two_defects (hl : OrdinaryLower) {m : ℕ} (hm : m % 3 ≠ 0) :
    Thin (defect (fun n => Fwd n m) 2) := by
  apply ((binary hl hm 0 (by decide)).union (binary hl hm 1 (by decide))).mono
  rintro n _ ⟨i,hi,h⟩
  interval_cases i <;> tauto

theorem three_defects (hl : OrdinaryLower) {m : ℕ} (hm : m % 3 ≠ 0) :
    Thin (defect (fun n => ¬ Fwd n m) 3) := by
  apply ((ternary hl hm 0 (by decide)).union
    ((ternary hl hm 1 (by decide)).union (ternary hl hm 2 (by decide)))).mono
  rintro n _ ⟨i,hi,h⟩
  interval_cases i <;> tauto

theorem conflict (P : ℕ → Prop) (ht : Thin (defect P 2))
    (hu : Thin (defect (fun n => ¬ P n) 3)) (h : Large P)
    (g : ∃ η : ℝ, 0 < η ∧ ∀ L : ℕ, ∃ k : ℕ, L ≤ k ∧
      η * (2:ℝ)^k ≤ (((Ico (2^k) (2*2^k)).filter (fun n => ¬ P n)).card : ℝ)) :
    False := by
  obtain ⟨ε,he,L,hL⟩ := propagate h ht
  obtain ⟨η,hn,g⟩ := g
  obtain ⟨U,hU⟩ := clean_parent (by decide : 2 ≤ 2) ht he
  obtain ⟨V,hV⟩ := clean_parent (by decide : 2 ≤ 3) hu hn
  obtain ⟨k,hk,hk'⟩ := g (max L (max U V))
  have hl : k < 2^k := Nat.lt_two_pow_self
  have hm : 0 < 2^k := by positivity
  obtain ⟨a,ha,_,ha'⟩ := hU (2^k) (by omega) hm (by
    push_cast; exact hL k (by omega))
  obtain ⟨b,hb,_,hb'⟩ := hV (2^k) (by omega) hm (by
    push_cast; convert hk' using 1; congr 3)
  obtain ⟨al,au⟩ := mem_Ico.mp ha
  obtain ⟨bl,bu⟩ := mem_Ico.mp hb
  obtain ⟨i,j,hij,hji⟩ := align a b (by omega) (by omega)
  exact overlap hm al au bl bu (by positivity) (by positivity) hij hji P
    (ha' i) (by simpa only [not_not] using hb' j)

#print axioms conflict
end RelaxedCollatz.Hole35Light.Sparse
