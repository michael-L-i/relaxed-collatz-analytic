import Attempts.hole35.MixDensity
import Attempts.hole35.SelectedPush

/-! Average of a weighted affine table for arbitrary signed inputs. -/
namespace RelaxedCollatz.Hole35Light.ReverseWord.Selected
open Finset Mix
noncomputable section

private theorem split_sum (f : ℕ → ℝ) (m n : ℕ) :
    ∑ j ∈ range (m * n), f j =
      ∑ k ∈ range n, ∑ i ∈ range m, f (m * k + i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

private theorem affine_sum (w : Word) (q : ℕ) (h : ℕ → ℝ) :
    (∑ i ∈ range (2 ^ q), h ((3 ^ w.length * i + num w) % 2 ^ q)) =
      ∑ z ∈ range (2 ^ q), h z := by
  let f := fun i => (3 ^ w.length * i + num w) % 2 ^ q
  let R := range (2 ^ q)
  have hi : Set.InjOn f ↑R := by
    intro i hi j hj h
    have hc : Nat.Coprime (2 ^ q) (3 ^ w.length) :=
      ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
    have hh : 3 ^ w.length * i + num w ≡ 3 ^ w.length * j + num w [MOD 2 ^ q] := h
    exact (Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) hh)).eq_of_lt_of_lt
        (mem_range.mp hi) (mem_range.mp hj)
  have he : R.image f = R := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x, _, rfl⟩ := mem_image.mp hz
      exact mem_range.mpr (Nat.mod_lt _ (by positivity))
    · exact (card_image_of_injOn hi).ge
  calc
    _ = ∑ z ∈ R.image f, h z := (sum_image hi).symm
    _ = _ := by rw [he]

theorem grid_average {s q : ℕ} (d : ℕ) (h : ℕ → ℝ) (hs : s ≤ q) :
    (∑ z ∈ range (2 ^ q), grid d s h z) / 2 ^ q =
      ((∑ z ∈ range (2^(q-s)), h z) / 2^(q-s)) / 3^d := by
  have hrow (k : ℕ) : ∑ i ∈ range (2 ^ s), grid d s h (2 ^ s * k + i) =
      slope d s * h k := by
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (by positivity)), add_zero]
    · rw [grid, ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by positivity)]
    intro i hi hne
    rw [grid, ite_eq_right]
    intro hdiv
    exact (mem_range.mp hi).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hne)
      ((Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr hdiv))
  have eq : 2 ^ q = 2 ^ s * 2 ^ (q - s) := by rw [← pow_add, Nat.add_sub_of_le hs]
  rw [eq, split_sum]
  simp_rw [hrow]
  rw [← Finset.mul_sum, slope]
  have hpow : (2 : ℝ) ^ q = 2 ^ s * 2 ^ (q - s) := by exact_mod_cast eq
  rw [hpow]
  field_simp


theorem push_average {w : Word} {q b : ℕ} {h : ℕ → ℝ}
    (hp : ∀ x y, x ≡ y [MOD 2^b] → h x = h y) (le : bits w + b ≤ q) :
    (∑ z ∈ range (2^q), push w h z) / 2^q =
      ((∑ z ∈ range (2^(q-bits w)), h z) / 2^(q-bits w)) / 3^w.length := by
  unfold push
  rw [← grid_average _ _ (by omega : bits w ≤ q)]; conv_rhs => rw [← affine_sum w]
  simp_rw [grid_lift hp le]

theorem push_distance {w : Word} {q b : ℕ} (le : bits w + b ≤ q) :
    (∑ z ∈ range (2^q), |push w (density b) z - push w (density (q-bits w)) z|)/2^q =
      distance limitLaw b (q-bits w) / 3^w.length := by
  let h := fun z => |density b z - density (q-bits w) z|
  have hp (x y : ℕ) (e : x ≡ y [MOD 2^(q-bits w)]) : h x = h y := by
    unfold h
    rw [density_period _ _ _ e,density_period b x y (e.of_dvd (pow_dvd_pow 2 (by omega)))]
  rw [← density_distance (by omega : b ≤ q-bits w),← push_average hp (by omega : bits w + (q-bits w) ≤ q)]
  congr 1
  apply sum_congr rfl
  intro z _
  unfold push grid h
  split
  · rw [← mul_sub,abs_mul,abs_of_pos (slope_pos _ _)]
  · simp

#print axioms push_distance
end
end RelaxedCollatz.Hole35Light.ReverseWord.Selected
