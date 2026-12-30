import Attempts.hole35.CoinPush

/-! Average of a weighted affine table for arbitrary signed inputs. -/
namespace RelaxedCollatz.Hole35Light.Sparse.Coin
open Finset
noncomputable section

private theorem split_sum (f : ℕ → ℝ) (m n : ℕ) :
    ∑ j ∈ range (m * n), f j =
      ∑ k ∈ range n, ∑ i ∈ range m, f (m * k + i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

private theorem affine_sum (w : Word) (q : ℕ) (h : ℕ → ℝ) :
    (∑ i ∈ range (3 ^ q), h (residue (3^q) (raw w i))) =
      ∑ z ∈ range (3 ^ q), h z := by
  let f := fun i : ℕ => residue (3^q) (raw w i)
  let R := range (3 ^ q)
  have hi : Set.InjOn f ↑R := by
    intro i hi j hj h
    have hc : Nat.Coprime (3 ^ q) (2 ^ w.length) :=
      ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
    have eq : raw w i ≡ raw w j [ZMOD 3^q] := by
      apply (residue_mod q _).symm.trans
      rw [show residue (3^q) (raw w i) = residue (3^q) (raw w j) from h]
      exact residue_mod _ _
    have e := eq.add_right (num w : ℤ)
    simp only [raw,sub_add_cancel] at e
    have hh : 2^w.length*i ≡ 2^w.length*j [MOD 3^q] := by
      apply Int.natCast_modEq_iff.mp
      exact_mod_cast e
    exact (Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one hh).eq_of_lt_of_lt
        (mem_range.mp hi) (mem_range.mp hj)
  have he : R.image f = R := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x, _, rfl⟩ := mem_image.mp hz
      apply mem_range.mpr
      unfold f residue
      have lt := Int.emod_lt_of_pos (raw w x) (by positivity : (0:ℤ) < ↑(3^q:ℕ))
      omega
    · exact (card_image_of_injOn hi).ge
  calc
    _ = ∑ z ∈ R.image f, h z := (sum_image hi).symm
    _ = _ := by rw [he]

private def grid (d s : ℕ) (h : ℕ → ℝ) (n : ℕ) :=
  if 3^s ∣ n then scale s d * h (n / 3^s) else 0

theorem grid_average {s q : ℕ} (d : ℕ) (h : ℕ → ℝ) (hs : s ≤ q) :
    (∑ z ∈ range (3 ^ q), grid d s h z) / 3 ^ q =
      ((∑ z ∈ range (3^(q-s)), h z) / 3^(q-s)) / 2^d := by
  have hrow (k : ℕ) : ∑ i ∈ range (3 ^ s), grid d s h (3 ^ s * k + i) =
      scale s d * h k := by
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (by positivity)), add_zero]
    · rw [grid, ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by positivity)]
    intro i hi hne
    rw [grid, ite_eq_right]
    intro hdiv
    exact (mem_range.mp hi).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hne)
      ((Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr hdiv))
  have eq : 3 ^ q = 3 ^ s * 3 ^ (q - s) := by rw [← pow_add, Nat.add_sub_of_le hs]
  rw [eq, split_sum]
  simp_rw [hrow]
  rw [← Finset.mul_sum, scale]
  have hpow : (3 : ℝ) ^ q = 3 ^ s * 3 ^ (q - s) := by exact_mod_cast eq
  rw [hpow]
  field_simp



private theorem grid_eq (s b q d : ℕ) (h : ℕ → ℝ) (hq : s+b ≤ q) (z : ℤ) :
    grid d s (fun n => h (n%3^b)) (residue (3^q) z) =
      if (3:ℤ)^s ∣ z then scale s d * h (residue (3^b) (z/3^s)) else 0 := by
  let n := residue (3^q) z
  have e : (n:ℤ) ≡ z [ZMOD (3:ℤ)^s*3^b] := by
    rw [← pow_add]
    exact (residue_mod q z).of_dvd (pow_dvd_pow 3 hq)
  have eq : 3^s ∣ n ↔ (3:ℤ)^s ∣ z := by
    have t := (e.of_dvd (dvd_mul_right _ _)).dvd_iff
    exact_mod_cast t
  unfold grid
  by_cases l : 3^s ∣ n
  · rw [ite_eq_left l,ite_eq_left (eq.mp l)]
    have dn : (3:ℤ)^s ∣ n := by exact_mod_cast l
    have ee : (n:ℤ)/3^s ≡ z/3^s [ZMOD 3^b] := by
      rw [Int.modEq_iff_dvd,← Int.mul_dvd_mul_iff_left (by positivity : (3:ℤ)^s ≠ 0),
        mul_sub,Int.mul_ediv_cancel' dn,Int.mul_ediv_cancel' (eq.mp l)]
      exact Int.modEq_iff_dvd.mp e
    congr 2
    apply congrArg h
    apply Int.ofNat_inj.mp
    rw [residue_pow]
    push_cast
    exact ee.eq
  · rw [ite_eq_right l,ite_eq_right (mt eq.mpr l)]

theorem lift_mean (h : ℕ → ℝ) {b n : ℕ} (hb : b ≤ n) :
    (∑ i ∈ range (3^n), h (i%3^b))/3^n = (∑ i ∈ range (3^b), h i)/3^b := by
  have eq : 3^n = 3^b*3^(n-b) := by rw [← pow_add,Nat.add_sub_of_le hb]
  have row (k : ℕ) : (∑ i ∈ range (3^b), h ((3^b*k+i)%3^b)) = ∑ i ∈ range (3^b), h i := by
    apply sum_congr rfl
    intro i hi
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (mem_range.mp hi)]
  rw [eq,split_sum]
  simp_rw [row]
  rw [sum_const,card_range,nsmul_eq_mul,show (3:ℝ)^n = 3^b*3^(n-b) by exact_mod_cast eq]
  push_cast
  field_simp

theorem push_mean (w : Word) (b q : ℕ) (h : ℕ → ℝ) (hq : ones w + b ≤ q) :
    (∑ a ∈ range (3^q), push w b h a)/3^q =
    ((∑ a ∈ range (3^b), h a)/3^b)/2^w.length := by
  rw [← lift_mean h (by omega : b ≤ q-ones w),
      ← grid_average _ _ (by omega : ones w ≤ q)]
  conv_rhs => rw [← affine_sum w]
  simp_rw [grid_eq _ _ _ _ h hq]
  rfl

#print axioms push_mean
end
end RelaxedCollatz.Hole35Light.Sparse.Coin
