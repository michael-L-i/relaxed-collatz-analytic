import Attempts.hole35.Pointwise

/-!
# Track `hole35`, round 6: two-term targets are cells only of doubly-exponentially large `n`

`D = m·3^b + 2^v` is a cell of `n` at level `k ≥ b` (`D + 3^k n = 2^h`) only if
`3^b ∣ 2^(h-v) - 1`, and the multiplicative order of `2` mod `3^b` is `2·3^(b-1)` (lifting the exponent,
Mathlib `Nat.multiplicity_pow_sub_pow`).  Hence `h ≥ v + 2·3^(b-1)` (`twoMonomial_cell_huge`): the
family-A zeros `11·3^b + 2^v` of the wide class-window (the only zeros found, exhaustively, at levels
4..13) are cells only of `n ≥ (2^(v + 2·3^(b-1)) - D)/3^(b+2)` (`familyA_cell_huge`).
-/

namespace RelaxedCollatz.Hole35

theorem three_pow_dvd_four_pow_sub_one {j b : ℕ} (hj : j ≠ 0) (h : 3 ^ b ∣ 4 ^ j - 1) :
    3 ^ (b - 1) ∣ j := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hm := Nat.multiplicity_pow_sub_pow (p := 3) (x := 4) (y := 1) (by decide) (by norm_num)
    (by norm_num) (by norm_num) hj
  simp only [one_pow] at hm
  have h3 : multiplicity 3 (4 - 1) = 1 := by norm_num [multiplicity_self]
  rw [h3] at hm
  have hle : b ≤ multiplicity 3 (4 ^ j - 1) := by
    have h1 : 1 < 4 ^ j := Nat.one_lt_pow hj (by norm_num)
    exact (Nat.pow_dvd_iff_le_multiplicity (by norm_num) (by omega)).mp h
  exact (pow_dvd_pow 3 (by omega)).trans (pow_multiplicity_dvd 3 j)

/-- The order of `2` modulo `3^b` divides every `m` with `3^b ∣ 2^m - 1`. -/
theorem two_pow_order {m b : ℕ} (hb : 1 ≤ b) (hm : 0 < m) (h : 3 ^ b ∣ 2 ^ m - 1) :
    2 * 3 ^ (b - 1) ∣ m := by
  have h3 : 3 ∣ 2 ^ m - 1 := (pow_dvd_pow 3 hb).trans (by simpa using h)
  obtain ⟨j, rfl | rfl⟩ : ∃ j, m = 2 * j ∨ m = 2 * j + 1 := ⟨m / 2, by omega⟩
  · have hj : j ≠ 0 := by omega
    rw [pow_mul] at h
    norm_num at h
    exact mul_dvd_mul_left 2 (three_pow_dvd_four_pow_sub_one hj h)
  · exfalso
    have h4 : (2 : ℕ) ^ (2 * j + 1) % 3 = 2 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
    have hp : 1 ≤ 2 ^ (2 * j + 1) := Nat.one_le_two_pow
    omega

/-- **Two-term targets are cells only of huge `n`.** -/
theorem twoMonomial_cell_huge {m b k v n h : ℕ} (hb : 1 ≤ b) (hk : b ≤ k) (hm : 1 ≤ m)
    (hcell : m * 3 ^ b + 2 ^ v + 3 ^ k * n = 2 ^ h) : v + 2 * 3 ^ (b - 1) ≤ h := by
  have hvh : v < h := by
    by_contra hh; push Not at hh
    have : 2 ^ h ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) hh
    have : 0 < m * 3 ^ b := by positivity
    omega
  obtain ⟨e, rfl⟩ : ∃ e, h = v + e := ⟨h - v, by omega⟩
  have he : 0 < e := by omega
  have hsplit : 3 ^ k = 3 ^ b * 3 ^ (k - b) := by rw [← pow_add]; congr 1; omega
  have hd1 : 3 ^ b ∣ 2 ^ v * (2 ^ e - 1) := by
    have hp : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    have e1 : 2 ^ v * (2 ^ e - 1) = 3 ^ b * (m + 3 ^ (k - b) * n) := by
      have e2 : 2 ^ v * (2 ^ e - 1) + 2 ^ v = 2 ^ (v + e) := by
        rw [pow_add, Nat.mul_sub, mul_one]; have : 2 ^ v ≤ 2 ^ v * 2 ^ e := Nat.le_mul_of_pos_right _ hp
        omega
      rw [hsplit] at hcell
      have : 2 ^ v * (2 ^ e - 1) = m * 3 ^ b + 3 ^ b * 3 ^ (k - b) * n := by omega
      rw [this]; ring
    rw [e1]; exact dvd_mul_right _ _
  have hcop : Nat.Coprime (3 ^ b) (2 ^ v) := by apply Nat.Coprime.pow; norm_num
  have hd2 : 3 ^ b ∣ 2 ^ e - 1 := hcop.dvd_of_dvd_mul_left hd1
  have := Nat.le_of_dvd he (two_pow_order hb he hd2)
  omega

/-- The family-A zeros of the wide class-window are cells only of doubly-exponentially large `n`. -/
theorem familyA_cell_huge {b v n h : ℕ} (hb : 1 ≤ b) (hcell : 11 * 3 ^ b + 2 ^ v + 3 ^ (b + 2) * n = 2 ^ h) :
    2 ^ (v + 2 * 3 ^ (b - 1)) ≤ 11 * 3 ^ b + 2 ^ v + 3 ^ (b + 2) * n := by
  rw [hcell]
  exact Nat.pow_le_pow_right (by norm_num) (twoMonomial_cell_huge hb (by omega) (by norm_num) hcell)

#print axioms twoMonomial_cell_huge
#print axioms familyA_cell_huge

end RelaxedCollatz.Hole35
