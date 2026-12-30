import Attempts.hole35.OrdinaryPositive
import Attempts.hole35.SelectedBridge

/-! Direct finite binary histograms at each required precision. -/
namespace RelaxedCollatz.Hole35Light.ReverseWord.Selected
open Finset Filter
noncomputable section

def histogram (Γ : ℕ → Finset Word) (d : ℕ → ℕ) (j a : ℕ) :=
  (2:ℝ)^(j+1) * law Γ d j (j+1) a

theorem hist_period (Γ : ℕ → Finset Word) (d : ℕ → ℕ) (j a b : ℕ)
    (e : a ≡ b [MOD 2^(j+1)]) : histogram Γ d j a = histogram Γ d j b := by
  have eq : hits Γ j (j+1) a = hits Γ j (j+1) b := by
    ext w
    simp only [hits,mem_filter]
    exact and_congr_right fun _ =>
      (((e.mul_left (3^w.length)).add_right (num w)).dvd_iff (dvd_refl _))
  unfold histogram law
  rw [eq]

theorem hist_peak (Γ : ℕ → Finset Word) (d : ℕ → ℕ) (j : ℕ) {p : ℝ}
    (mass : p ≤ ((Γ j).card : ℝ) / 3^d j) : ∃ y, p ≤ histogram Γ d j y := by
  let M := 2^(j+1)
  have pos : 0 < M := by unfold M; positivity
  have cv : Γ j ⊆ (range M).biUnion (hits Γ j (j+1)) := by
    intro w hw
    let f := fun a => (3^w.length * a + num w) % M
    have g : (range M).image f = range M := by
      apply eq_of_subset_of_card_le
      · intro z hz
        obtain ⟨a,_,rfl⟩ := mem_image.mp hz
        exact mem_range.mpr (Nat.mod_lt _ pos)
      · rw [card_image_of_injOn]
        intro a ha b hb he
        have r : 3^w.length*a + num w ≡ 3^w.length*b + num w [MOD M] := he
        exact (Nat.ModEq.cancel_left_of_coprime
          (show Nat.Coprime M (3^w.length) from (by decide : Nat.Coprime 2 3).pow _ _)
          (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) r)).eq_of_lt_of_lt
            (mem_range.mp ha) (mem_range.mp hb)
    obtain ⟨a,ha,e⟩ := mem_image.mp (show 0 ∈ (range M).image f by rw [g,mem_range]; exact pos)
    exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hw,Nat.dvd_of_mod_eq_zero e⟩⟩
  have le := (card_le_card cv).trans card_biUnion_le
  suffices h : ∑ _a ∈ range M, p ≤ ∑ a ∈ range M, histogram Γ d j a by
    obtain ⟨a,_,ha⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr pos.ne') h
    exact ⟨a,ha⟩
  unfold histogram law
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum,← Finset.sum_div]
  unfold M at *
  push_cast
  exact mul_le_mul_of_nonneg_left (mass.trans (div_le_div_of_nonneg_right
    (by exact_mod_cast le) (by positivity))) (by positivity)

structure StableBinary where
  Γ : ℕ → Finset Word
  d : ℕ → ℕ
  B : ℕ
  C : ℕ
  p : ℝ
  e : ℕ → ℝ
  hp : 0 < p
  words : ∀ᶠ j in atTop, ∀ w ∈ Γ j, w.length = d j ∧ CutBounds B C j w
  mass : ∃ᶠ j in atTop, p ≤ ((Γ j).card:ℝ) / 3^d j
  summable : Summable e
  loss : ∀ᶠ j in atTop, ∀ a, histogram Γ d j a - histogram Γ d (j+1) a ≤ e j

theorem words_of_histogram (A : StableBinary) : WordBound := by
  obtain ⟨Q,y,H⟩ := Sparse.stable_residue 2 (histogram A.Γ A.d) (fun j => j+1)
    (hist_period A.Γ A.d) A.hp (A.mass.mono fun j hj => hist_peak A.Γ A.d j hj)
    A.summable A.loss
  obtain ⟨L,hL⟩ := eventually_atTop.mp (H.and A.words)
  refine ⟨max 2 (max Q L),y,by omega,fun a _ ha =>
    ⟨A.B,A.C,A.p/4,div_pos A.hp (by norm_num),fun N hn => ?_⟩⟩
  obtain ⟨lower,cut⟩ := hL N (by omega)
  have lo := lower a (Nat.ModEq.of_dvd (pow_dvd_pow 2 (by omega)) ha)
  obtain ⟨S,hS,h⟩ := charge (a := a) (B := A.B) (C := A.C) (d := A.d N)
    (show 0 < N by omega) (hits A.Γ N (N+1) a) (by
      intro v hv
      obtain ⟨hv',he⟩ := mem_filter.mp hv
      exact ⟨(cut v hv').1,(cut v hv').2,he⟩)
  refine ⟨S,hS,?_⟩
  unfold histogram law at lo
  rw [pow_succ] at lo
  have g := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2^N by positivity)
  rw [mul_sum] at g
  conv_rhs at g => simp only [← mul_div_assoc,mul_one]
  linarith only [lo,g]

#print axioms hist_peak
#print axioms words_of_histogram
end
end RelaxedCollatz.Hole35Light.ReverseWord.Selected
