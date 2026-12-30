import Attempts.hole35.Pow2EndLight

/-!
# Track `hole35`, round 370 (ledger A894): the trap obstruction for the whole Terras family `c·2^k − 1`

Paper: notes §1744–§1747.  After its first `k` halvings, any relaxed walk from `n = c·2^k − 1` sits at an off-ray end point
`X = c·3^v − b'` (`v = v* + i`, `1 ≤ b'`, `2^(k+1) b' ≤ 3^v + 1`).  If `X ≡ −Q (mod 2^H)` for the trap value `Q`, every
continuation with `H` halvings ends `≥ X / Q` (`neg_trap_value`).  The two cores below show `X / Q > n`, i.e. no descent:

* `trapA_no_descent` (`c ≡ 5, 7 mod 8`, trap `c·3^ν = −1`, `Q = 3^i + b'`): needs only `3^(v*) > 2^(k+1)` — always true
  for `k ≥ 2` — so **no condition on `r'`**.
* `trapB_no_descent` (`c ≡ 1, 3 mod 8`, trap `c·3^(ν+1) = −7`, `Q = 7·3^(i−1) + b'`, `i ≥ 1`): needs `3·3^(v*) > 14·2^k`
  (`r' > 14/3`), independent of `c` (`c = 1` is round 362's Theorem B).
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

/-- Arithmetic core, case A. -/
theorem trapA_core {c P T A b : Nat} (hc : 1 ≤ c) (hP : 1 ≤ P) (hA : 2 * T < A) (hb : 2 * T * b ≤ P * A + 1) :
    (P + b) * (c * T) < c * P * A + P := by
  have h1 : c * P * (2 * T + 1) ≤ c * P * A := Nat.mul_le_mul_left _ hA
  have h2 : c * (2 * T * b) ≤ c * (P * A + 1) := Nat.mul_le_mul_left _ hb
  nlinarith

/-- **Case A** (`c·3^ν = −1`): with `X + b' = c·3^i·A`, `Q = 3^i + b'`, `n + 1 = c·2^k`, `3^(v*) = A > 2^(k+1)`,
`2^(k+1) b' ≤ 3^i A + 1`, and `2^H ∣ X + Q`, every walk from `X` with `H` halvings ends strictly above `n`. -/
theorem trapA_no_descent {c A k i b X Q m v H n : Nat} (hc : 1 ≤ c) (hX : X + b = c * 3 ^ i * A)
    (hQ : Q = 3 ^ i + b) (hn : n + 1 = c * 2 ^ k) (hA : 2 * 2 ^ k < A) (hb : 2 * 2 ^ k * b ≤ 3 ^ i * A + 1)
    (hdiv : 2 ^ H ∣ X + Q) (hs : Steps X m v H) : n < m := by
  have hP : 1 ≤ 3 ^ i := Nat.one_le_pow _ _ (by norm_num)
  have hQ1 : 1 ≤ Q := by omega
  have hval := neg_trap_value hs hQ1 hdiv
  have hcore := trapA_core (P := 3 ^ i) (T := 2 ^ k) hc hP hA hb
  -- Q * n < X
  have hQn : Q * n < X := by
    have e1 : Q * (n + 1) = (3 ^ i + b) * (c * 2 ^ k) := by rw [hQ, hn]
    have : Q * n + Q = Q * (n + 1) := by ring
    nlinarith
  have : Q * n < Q * m := lt_of_lt_of_le hQn hval
  exact Nat.lt_of_mul_lt_mul_left this

/-- Arithmetic core, case B (`P = 3^(i−1)`, so `3^i = 3P`). -/
theorem trapB_core {c P T A b : Nat} (hc : 1 ≤ c) (hP : 1 ≤ P) (hA : 14 * T < 3 * A)
    (hb : 2 * T * b ≤ 3 * P * A + 1) :
    (7 * P + b) * (c * T) < c * (3 * P) * A + 7 * P := by
  have h1 : c * P * (14 * T + 1) ≤ c * P * (3 * A) := Nat.mul_le_mul_left _ hA
  have h2 : c * (2 * T * b) ≤ c * (3 * P * A + 1) := Nat.mul_le_mul_left _ hb
  nlinarith

/-- **Case B** (`c·3^(ν+1) = −7`, `i ≥ 1`): with `X + b' = c·3^i·A`, `Q = 7·3^(i−1) + b'`, `3·3^(v*) > 14·2^k`,
`2^(k+1) b' ≤ 3^i A + 1`, `2^H ∣ X + Q`: every walk from `X` with `H` halvings ends strictly above `n = c·2^k − 1`. -/
theorem trapB_no_descent {c A k j b X Q m v H n : Nat} (hc : 1 ≤ c) (hX : X + b = c * (3 * 3 ^ j) * A)
    (hQ : Q = 7 * 3 ^ j + b) (hn : n + 1 = c * 2 ^ k) (hA : 14 * 2 ^ k < 3 * A)
    (hb : 2 * 2 ^ k * b ≤ 3 * 3 ^ j * A + 1) (hdiv : 2 ^ H ∣ X + Q) (hs : Steps X m v H) : n < m := by
  have hP : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by norm_num)
  have hQ1 : 1 ≤ Q := by omega
  have hval := neg_trap_value hs hQ1 hdiv
  have hcore := trapB_core (P := 3 ^ j) (T := 2 ^ k) hc hP hA hb
  have hQn : Q * n < X := by
    have e1 : Q * (n + 1) = (7 * 3 ^ j + b) * (c * 2 ^ k) := by rw [hQ, hn]
    have : Q * n + Q = Q * (n + 1) := by ring
    nlinarith
  have : Q * n < Q * m := lt_of_lt_of_le hQn hval
  exact Nat.lt_of_mul_lt_mul_left this

#print axioms trapA_no_descent
#print axioms trapB_no_descent

end RelaxedCollatz.Hole35Light
