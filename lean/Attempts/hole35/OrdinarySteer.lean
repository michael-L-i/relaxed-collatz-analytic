import Attempts.hole35.OrdinarySeed
import Attempts.hole35.CellOrder

/-! Uniform transfer of ordinary predecessor estimates from a single
ternary cylinder, via the order of two modulo powers of three. -/
namespace RelaxedCollatz.Hole35Light.Sparse

def LocalLower (q y : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ b : ℕ, 0 < b → b % 2 = 1 →
    b ≡ y [MOD 3^q] → (∀ d : ℕ, 0 < d → step^[d] b ≠ b) →
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      (b:ℝ)⁻¹ * (c * Real.log X) ≤ reciprocalMass (Anc b) X

open Finset

private theorem mod_unit {m z : ℕ} (h : Nat.Coprime m z) : Nat.Coprime m (z % m) := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, ← Nat.gcd_rec]
  exact h

theorem steer_exp (q y b : ℕ) (hb : b % 3 ≠ 0) :
    ∃ e, 1 ≤ e ∧ e ≤ 2 * 3 ^ q ∧ 2 ^ e * b ≡ 3 * y + 1 [MOD 3 ^ (q+1)] := by
  let m := 3 ^ (q+1)
  let f := fun i : ℕ => (2 ^ (i+1) * b) % m
  have cop (i : ℕ) : Nat.Coprime m (2 ^ (i+1) * b) :=
    ((by decide : Nat.Coprime 3 2).pow (q+1) (i+1)).mul_right
      ((Nat.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬ 3 ∣ b)).pow_left _)
  have anti (i j : ℕ) (hj : j < 2 * 3 ^ q) (he : f i = f j) : j ≤ i := by
    by_contra! ht
    have h : 2 ^ (i+1) * b * 1 ≡ 2 ^ (i+1) * b * 2 ^ (j-i) [MOD m] := by
      rw [mul_one, mul_right_comm, ← pow_add, show i+1+(j-i) = j+1 by omega]
      exact he
    have h' := Nat.ModEq.cancel_left_of_coprime (cop i) h
    have hd := (Nat.modEq_iff_dvd' (Nat.one_le_two_pow (n := j-i))).mp h'
    have hu := Hole35.two_pow_order (b := q+1) (by omega) (by omega : 0 < j-i) hd
    have := Nat.le_of_dvd (by omega : 0 < j-i) hu
    simp only [Nat.add_sub_cancel] at this
    omega
  have hi : Set.InjOn f ↑(range (2 * 3 ^ q)) := by
    intro i hi j hj h
    exact le_antisymm (anti j i (mem_range.mp hi) h.symm) (anti i j (mem_range.mp hj) h)
  have all : (range (2 * 3 ^ q)).image f = (range m).filter (Nat.Coprime m) := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by unfold m; positivity)),
        mod_unit (cop i)⟩
    · rw [card_image_of_injOn hi, card_range]
      change Nat.totient (3^(q+1)) ≤ _
      rw [Nat.totient_prime_pow_succ Nat.prime_three, mul_comm]
  have hy : (3*y+1)%m ∈ (range m).filter (Nat.Coprime m) :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by unfold m; positivity)),
      mod_unit ((Nat.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬ 3 ∣ 3*y+1)).pow_left _)⟩
  rw [← all] at hy
  obtain ⟨i,hi,e⟩ := mem_image.mp hy
  exact ⟨i+1,by omega,mem_range.mp hi,e⟩

theorem steer_unit (q y a : ℕ) (ha : a % 3 ≠ 0) :
    ∃ z : ℕ, 0 < z ∧ z % 2 = 1 ∧ z ≡ y [MOD 3^q] ∧
      z ≤ (2 ^ (2 * 3 ^ q) * 64) * a ∧ Anc a z ∧
      ∀ d : ℕ, 0 < d → step^[d] z ≠ z := by
  obtain ⟨b,hb,_,hu,hle,hba,hn⟩ := seed a ha
  obtain ⟨e,he,hE,h⟩ := steer_exp q y b hu
  have h3 := h.of_dvd (dvd_pow_self 3 (by omega))
  unfold Nat.ModEq at h3
  have hd : 2 ∣ 2 ^ e * b := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  let z := 2 ^ e * b / 3
  have hz : 3*z+1 = 2 ^ e * b := by unfold z; omega
  have zo : z % 2 = 1 := by omega
  have zm : z ≡ y [MOD 3^q] := by
    rw [← hz, pow_succ'] at h
    exact Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0)
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) h)
  have hs : step z = 2 ^ e * b := by unfold step; split <;> omega
  have path : step^[e+1] z = b := by
    rw [Function.iterate_succ_apply, hs]
    clear * - b e
    induction e with
    | zero => simp
    | succ e ih =>
      rw [pow_succ', mul_assoc, Function.iterate_succ_apply]
      have even (v : ℕ) : step (2*v) = v := by unfold step; split <;> omega
      rw [even, ih]
  refine ⟨z,by omega,zo,zm,?_,?_,?_⟩
  · rw [mul_assoc]
    exact (show z ≤ 2 ^ e * b by omega).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hE) hle)
  · obtain ⟨i,hi⟩ := hba
    exact ⟨i+(e+1), by rw [Function.iterate_add_apply, path, hi]⟩
  · intro d hp hfix
    apply hn d hp
    rw [← path, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hfix]

theorem ordinary_of_local {q y : ℕ} (hl : LocalLower q y) : OrdinaryLower := by
  classical
  obtain ⟨c,hc,h⟩ := hl
  let K : ℕ := 2 ^ (2 * 3 ^ q) * 64
  have hk : 0 < K := by unfold K; positivity
  refine ⟨c / K, by positivity, fun a ha => ?_⟩
  obtain ⟨b,hb,ho,hu,hle,hba,hn⟩ := steer_unit q y a ha
  obtain ⟨N,hN⟩ := h b hb ho hu hn
  refine ⟨max N 1, fun X hX => ?_⟩
  have lg : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  have inv : ((K:ℝ) * a)⁻¹ ≤ (b:ℝ)⁻¹ :=
    inv_anti₀ (by positivity) (by exact_mod_cast (show b ≤ K*a from hle))
  calc
    _ = ((K:ℝ) * a)⁻¹ * (c * Real.log X) := by rw [mul_inv]; ring
    _ ≤ (b:ℝ)⁻¹ * (c * Real.log X) := mul_le_mul_of_nonneg_right inv (by positivity)
    _ ≤ _ := hN X (by omega)
    _ ≤ _ := by
      unfold reciprocalMass
      apply Finset.sum_le_sum
      intro n _
      by_cases hh : Anc b n
      · have hry : Anc a n := by
          obtain ⟨i,hi⟩ := hba
          obtain ⟨j,hj⟩ := hh
          exact ⟨i+j, by rw [Function.iterate_add_apply, hj, hi]⟩
        simp [hh,hry]
      · simp only [ite_eq_right hh]
        split <;> positivity

#print axioms steer_exp
#print axioms steer_unit
#print axioms ordinary_of_local
end RelaxedCollatz.Hole35Light.Sparse
