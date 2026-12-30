import Attempts.hole35.Cert21CellStepLight

/-!
# Track `hole35`, round 412 (ledger A936): a hole at a CERT21 cell forces a smaller hole (top-column T-descent)

Paper: notes §1905–§1908.  The first cell of `N` is irreducible for staircase steps (A935), but the hole calculus of
A923 still applies to its offset.  For a cell (`8δ + K·3^m = 2^h + 4`, `2^h < (K + 3)·3^m`, A921):

* `cell_offset_small` : `2δ < (7·3^(m−2) − 3) − ...`, precisely `2δ + 3 < 7·3^(m−2)` for `m ≥ 5` — the offset lies below
  the top root windows `R_(m−1), R_(m−2)`.
* `cell_hole_descends` : if `δ` is a hole, `k ∈ {m − 1, m − 2}`, `B_k ≤ δ` and `δ ≡ B_k (mod 2)`, then
  `t = (δ − B_k)/2` is a hole (T-descent with the size alternative `t < B_(k+1)`).
By `downgap_column` the smaller hole is a DOWN half-gap with coefficient `(3K' + 1)/2` (`k = m − 1`) or `(9K' + 1)/2`
(`k = m − 2`).  So a hole at a cell offset with `δ ≥ B_(m−1)` (≈ 56% of the offset range), or `δ ≥ B_(m−2)` with the
parity of `m − 2`, is NOT primitive.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem cell_offset_small {K m h δ : Nat} (hm : 5 ≤ m) (hgap : 8 * δ + K * 3 ^ m = 2 ^ h + 4)
    (hcell : 2 ^ h < (K + 3) * 3 ^ m) : 2 * δ + 3 < 7 * 3 ^ (m - 2) := by
  have e : 3 ^ m = 9 * 3 ^ (m - 2) := by
    rw [show m = (m - 2) + 2 by omega, Nat.pow_add]; norm_num; ring
  have h5 : 27 ≤ 3 ^ (m - 2) := by
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ (m - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : (K + 3) * 3 ^ m = K * 3 ^ m + 3 * 3 ^ m := by ring
  rw [h1] at hcell
  rw [e] at hgap hcell
  generalize 3 ^ (m - 2) = P at hgap hcell h5 ⊢
  generalize K * (9 * P) = R at hgap hcell
  omega

theorem cell_hole_descends {K m h δ k : Nat} (hm : 5 ≤ m) (hgap : 8 * δ + K * 3 ^ m = 2 ^ h + 4)
    (hcell : 2 ^ h < (K + 3) * 3 ^ m) (hk : k = m - 1 ∨ k = m - 2) (hB : Bq k ≤ δ)
    (hpar : (δ - Bq k) % 2 = 0) (hole : ∀ c, ¬ InA c δ) : ∀ c, ¬ InA c ((δ - Bq k) / 2) := by
  have hs := cell_offset_small hm hgap hcell
  have he : δ = 2 * ((δ - Bq k) / 2) + Bq k := by omega
  refine T_descent hole he (Or.inl ?_)
  rcases hk with rfl | rfl
  · -- k = m − 1: t < B_m
    have b1 := two_Bq (m - 1)
    have b2 := two_Bq (m - 1 + 1)
    have e1 : 3 ^ (m - 1) = 3 * 3 ^ (m - 2) := by rw [← Nat.pow_succ']; congr 1; omega
    have e2 : 3 ^ (m - 1 + 1) = 9 * 3 ^ (m - 2) := by
      rw [show m - 1 + 1 = (m - 2) + 2 by omega, Nat.pow_add]; norm_num; ring
    rw [e1] at b1; rw [e2] at b2
    generalize 3 ^ (m - 2) = P at hs b1 b2
    omega
  · -- k = m − 2: t < B_(m−1)
    have b1 := two_Bq (m - 2)
    have b2 := two_Bq (m - 2 + 1)
    have e2 : 3 ^ (m - 2 + 1) = 3 * 3 ^ (m - 2) := by rw [Nat.pow_succ]; ring
    rw [e2] at b2
    generalize 3 ^ (m - 2) = P at hs b1 b2
    omega

#print axioms cell_offset_small
#print axioms cell_hole_descends

end RelaxedCollatz.Hole35Light
