import Attempts.hole35.SelectedPush

/-! Realization of selected prefix sums and their exact increments. -/
namespace RelaxedCollatz.Hole35Light.ReverseWord.Selected
open Finset Filter
noncomputable section

private theorem bits_bound (w : Word) : bits w ≤ 2*w.length := by
  induction w with
  | nil => simp [bits]
  | cons i w ih => rw [bits,List.length_cons]; omega

theorem bundle_append {A S : Finset Word} {b : ℕ} (ha : ∀ u ∈ A, u.length = b)
    (h : ℕ → ℝ) (z : ℕ) :
    bundle ((A ×ˢ S).image (fun p => p.1 ++ p.2)) h z = bundle S (bundle A h) z := by
  unfold bundle
  rw [sum_image, sum_product, sum_comm]
  · apply sum_congr rfl
    intro w _
    simp only [push_append]
    by_cases hd : 2^bits w ∣ 3^w.length*z + num w
    · obtain ⟨y,hy⟩ := hd
      simp only [push_eval (show Fits z w y from hy.symm),mul_sum]
    · simp only [push,grid,ite_eq_right hd,sum_const_zero]
  · rintro ⟨v,w⟩ hv ⟨v',w'⟩ hv' e
    exact Prod.ext_iff.mpr (List.append_inj e
      ((ha v (mem_product.mp hv).1).trans (ha v' (mem_product.mp hv').1).symm))

theorem bundle_sub (S : Finset Word) (f g : ℕ → ℝ) (z : ℕ) :
    bundle S f z - bundle S g z = bundle S (fun x => f x - g x) z := by
  unfold bundle
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  unfold push grid
  split <;> ring

theorem bundle_period {A : Finset Word} {b b' q : ℕ} {h : ℕ → ℝ}
    (ha : ∀ u ∈ A, u.length = b) (hp : ∀ x y, x ≡ y [MOD 2^b'] → h x = h y)
    (le : 2*b + b' ≤ q) (x y : ℕ) (e : x ≡ y [MOD 2^q]) : bundle A h x = bundle A h y := by
  apply sum_congr rfl
  intro u hu
  exact push_period hp (by have := bits_bound u; rw [ha u hu] at this; omega) x y e

theorem bundle_filter (S : Finset Word) {h : ℕ → ℝ} {R : ℕ}
    (hp : ∀ x y, x ≡ y [MOD R] → h x = h y) (z : ℕ) :
    bundle S h z =
      ∑ w ∈ S.filter (fun w => 2^bits w ∣ 3^w.length*z + num w),
        slope w.length (bits w) * h (((3^w.length*z + num w) / 2^bits w) % R) := by
  rw [sum_filter]
  apply sum_congr rfl
  intro w _
  rw [push,grid,hp _ _ (Nat.mod_modEq _ _)]

theorem block_step_bundle {Γ : ℕ → Finset Word} {d b : ℕ → ℕ}
    {D : ℕ → ℕ → ℝ} (hp : ∀ m x y, x ≡ y [MOD 2^m] → D m x = D m y)
    {K B Ω : ℝ} {j : ℕ} {A : Finset Word}
    (ha : ∀ u ∈ A, u.length = b j)
    (rec : Γ (j+1) = (A ×ˢ Γ j).image (fun p => p.1 ++ p.2))
    (len : ∀ w ∈ Γ j, w.length = d j)
    (bound : ∀ w ∈ Γ j, (num w : ℝ) ≤ 3^(d j)*B)
    (hs : ∀ w ∈ Γ j, slope (d j) (bits w) ≤ Ω)
    (hΩ : 0 ≤ Ω)
    (hc : (2:ℝ)*d j + 1 ≤ K * j^3)
    (hk : B + Ω * 2^(2*b j + b (j+1)) ≤ K)
    (hu : (∑ r ∈ range (2^(2*b j + b (j+1))),
      |bundle A (D (b (j+1))) r - D (b j) r|) / 2^(2*b j + b (j+1)) ≤ K / (j:ℝ)^6)
    (z : ℕ) : BlockStep K B (fun i => bundle (Γ i) (D (b i))) j z := by
  let R : ℕ := 2^(2*b j + b (j+1))
  let u := fun r => bundle A (D (b (j+1))) r - D (b j) r
  have per : ∀ x y, x ≡ y [MOD R] → u x = u y := by
    intro x y e
    exact congrArg₂ (· - ·) (bundle_period ha (hp _) le_rfl x y e)
      (hp _ x y (e.of_dvd (pow_dvd_pow 2 (by omega : b j ≤ 2*b j + b (j+1)))))
  refine ⟨(Γ j).filter (fun w => 2^bits w ∣ 3^w.length*z + num w),range (2*d j+1),
    d j,R,Ω,(fun w => (3^w.length*z + num w)/2^bits w),u,by unfold R; positivity,hΩ,?_,?_,?_,?_,?_⟩
  · intro w hw
    obtain ⟨hw,hdiv⟩ := mem_filter.mp hw
    refine ⟨Nat.mul_div_cancel' hdiv,len w hw,mem_range.mpr ?_,bound w hw,hs w hw⟩
    have := bits_bound w
    rw [len w hw] at this
    omega
  · dsimp only
    rw [rec,bundle_append ha,bundle_sub,bundle_filter _ per]
    apply sum_congr rfl
    intro w hw
    rw [len w (mem_filter.mp hw).1]
  · simpa using hc
  · simpa [R] using hk
  · simpa [R,u] using hu

#print axioms block_step_bundle

theorem wordBound_bundle {Γ : ℕ → Finset Word} {d b : ℕ → ℕ}
    {D : ℕ → ℕ → ℝ} (per : ∀ m x y, x ≡ y [MOD 2^m] → D m x = D m y)
    (massD : ∀ m, ∑ a ∈ range (2^m), D m a = 2^m)
    {p K : ℝ} {B C : ℕ} (hp : 0 < p) (hK : 0 ≤ K)
    (len : ∀ j, ∀ v ∈ Γ j, v.length = d j)
    (cut : ∀ N : ℕ, 0 < N → ∀ᶠ j in atTop, ∀ v ∈ Γ j, CutBounds B C N v)
    (mass : ∀ᶠ j in atTop, p ≤ law Γ d j 0 0)
    (step : ∀ᶠ j in atTop, ∀ z, BlockStep K B (fun i => bundle (Γ i) (D (b i))) j z) :
    WordBound := by
  let h := fun (j : ℕ) (_ : Word) => D (b j)
  let q := fun j => 2*d j + b j
  have le (j : ℕ) (w : Word) (hw : w ∈ Γ j) : bits w + b j ≤ q j := by
    have := bits_bound w
    rw [len j w hw] at this
    exact Nat.add_le_add_right this _
  have cost (j : ℕ) (w : Word) (hw : w ∈ Γ j) : bits w ≤ q j := by
    have := le j w hw
    omega
  have norm (j : ℕ) (w : Word) (hw : w ∈ Γ j) :
      ∑ z ∈ range (2^(q j - bits w)), h j w z = (2:ℝ)^(q j - bits w) := by
    have := le j w hw
    exact table_lift _ (by omega : b j ≤ q j - bits w) (per _) (massD _)
  have eq : (fromTables (d := d) h cost norm).g = fun i => bundle (Γ i) (D (b i)) := by
    funext i z
    apply sum_congr rfl
    intro w hw
    change grid (d i) (bits w) (D (b i)) ((3^w.length*z + num w) % 2^q i) = push w (D (b i)) z
    rw [grid_lift (per _) (le i w hw),push,len i w hw]
  apply wordBound_of_tables h cost norm hp hK len cut mass
  rw [eq]
  exact step

#print axioms wordBound_bundle
end
end RelaxedCollatz.Hole35Light.ReverseWord.Selected
