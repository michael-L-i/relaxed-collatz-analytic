import Attempts.hole35.DiagLight
import Attempts.hole35.AncLight

/-!
# Track `hole35`, scoped attack round 60 (A587): a W₂ cell whose offset has a centre decomposition has a low exponent

For a W₂ cell `(a, k)` (`R = 2^a % 3^k > B_k`, offset `q = R - B_k`):

* `cell_eq`          : `2^(a+1) = (2q - 1) + 3^k * N` with `N ≥ 1` (`N = 2^(a+1) / 3^k`).
* `cell_centre_low`  : if `q + B_V = 2^L + 3^V * r` with `r ≥ 1` and `2^L + 2 ≤ 3^V` (the hypothesis of the Centre Lemma), then `2 * L < a`.
* `cell_centre_small`: if moreover `q + 1 < 2^(L+2)` (so that `q` IS a hole in every `A_c` when `L` is its top exponent, `centre_block`), then
  `(q + 1)^2 < 2^(a+4)`: a centre hole can only meet a cell if the offset is below `4·2^(a/2)`.

So a counterexample to W₂ of centre type has offset `q < 2^(k+2)` (against `B_k ≈ 3^k/2`).  This is the one-step case of `ancestor_bound`
stated on cells; it does not prove W₂.
-/

namespace RelaxedCollatz.Hole35Light

theorem cell_eq {a k : ℕ} (hR : Bq k < 2 ^ a % 3 ^ k) :
    2 ^ (a + 1) = (2 * (2 ^ a % 3 ^ k - Bq k) - 1) + 3 ^ k * (2 ^ (a + 1) / 3 ^ k) ∧ 1 ≤ 2 ^ (a + 1) / 3 ^ k := by
  have hpos : 0 < 3 ^ k := Nat.pos_of_ne_zero (by positivity)
  have hcp := cell_position hR
  have hdm := Nat.div_add_mod (2 ^ (a + 1)) (3 ^ k)
  have hB := two_Bq k
  have hle : 2 ^ a % 3 ^ k ≤ 2 ^ a := Nat.mod_le _ _
  have h2 : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; ring
  refine ⟨by omega, ?_⟩
  exact (Nat.one_le_div_iff hpos).mpr (by omega)

/-- **A centre decomposition of a cell offset has a low exponent.** -/
theorem cell_centre_low {a k L V r : ℕ} (hR : Bq k < 2 ^ a % 3 ^ k)
    (hq : (2 ^ a % 3 ^ k - Bq k) + Bq V = 2 ^ L + 3 ^ V * r) (hr : 1 ≤ r) (hc : 2 ^ L + 2 ≤ 3 ^ V) : 2 * L < a := by
  obtain ⟨hcell, hN⟩ := cell_eq hR
  have hBV := two_Bq V
  have hBk := two_Bq k
  have hlt : 2 ^ a % 3 ^ k < 3 ^ k := Nat.mod_lt _ (Nat.pos_of_ne_zero (by positivity))
  have e1 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
  have hmul : 3 ^ V * (2 * r - 1) = 2 * (3 ^ V * r) - 3 ^ V := by
    rw [Nat.mul_sub, Nat.mul_one]; congr 1; ring
  have hrpos : 3 ^ V ≤ 3 ^ V * r := Nat.le_mul_of_pos_right _ (by omega)
  -- Z = 2q - 1 = 2^(L+1) + 3^V (2r - 1)
  have hZ : 2 * (2 ^ a % 3 ^ k - Bq k) - 1 = 2 ^ (L + 1) + 3 ^ V * (2 * r - 1) := by
    rw [hmul]; omega
  -- V ≤ k, because 3^V ≤ Z < 3^k
  have hVk : V ≤ k := by
    by_contra hcon
    push_neg at hcon
    have : 3 ^ k < 3 ^ V := Nat.pow_lt_pow_right (by norm_num) hcon
    omega
  -- L + 1 ≤ a + 1, because 2^(L+1) ≤ Z < 2^(a+1)
  have hLa : L + 1 ≤ a + 1 := by
    by_contra hcon
    push_neg at hcon
    have h1 : 2 ^ (a + 1) < 2 ^ (L + 1) := Nat.pow_lt_pow_right (by norm_num) hcon
    have h2 : 0 < 3 ^ k * (2 ^ (a + 1) / 3 ^ k) := Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) (by omega)
    omega
  have hb := ancestor_bound_peel (b := a + 1) (k := k) (hcell.trans (by rw [hZ])) hN
    (Peel.one L V (2 * r - 1)) hLa hVk
  have h3 : 2 ^ L < 2 ^ (a + 1 - L - 1) := by omega
  have h4 : L < a + 1 - L - 1 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h3
  omega

/-- **A centre hole can only be the offset of a cell if it is small.** -/
theorem cell_centre_small {a k L V r : ℕ} (hR : Bq k < 2 ^ a % 3 ^ k)
    (hq : (2 ^ a % 3 ^ k - Bq k) + Bq V = 2 ^ L + 3 ^ V * r) (hr : 1 ≤ r) (hc : 2 ^ L + 2 ≤ 3 ^ V)
    (hblock : (2 ^ a % 3 ^ k - Bq k) + 1 < 2 ^ (L + 2)) :
    ((2 ^ a % 3 ^ k - Bq k) + 1) ^ 2 < 2 ^ (a + 4) := by
  have hL := cell_centre_low hR hq hr hc
  have h1 : ((2 ^ a % 3 ^ k - Bq k) + 1) ^ 2 < (2 ^ (L + 2)) ^ 2 := Nat.pow_lt_pow_left hblock (by norm_num)
  have h2 : (2 ^ (L + 2)) ^ 2 = 2 ^ (2 * L + 4) := by rw [← pow_mul]; congr 1; ring
  have h3 : 2 ^ (2 * L + 4) ≤ 2 ^ (a + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- Control (non-vacuous): the cell `(a, k) = (14, 9)` has offset `6543`, and `6543 + B_2 = 2^2 + 3^2 * 727`; conclusion `2 * 2 < 14`. -/
example : 2 * 2 < 14 :=
  cell_centre_low (a := 14) (k := 9) (L := 2) (V := 2) (r := 727) (by decide) (by decide) (by norm_num) (by norm_num)

#print axioms cell_eq
#print axioms cell_centre_low
#print axioms cell_centre_small

end RelaxedCollatz.Hole35Light
