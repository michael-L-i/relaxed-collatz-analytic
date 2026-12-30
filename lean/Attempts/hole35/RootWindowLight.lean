import Attempts.hole35.HalfGapDescentLight

/-!
# Track `hole35`, round 399 (ledger A923): roots of Ḡ live in the top quarter of their parity interval; DOWN half-gaps
are closed under columns too

Paper: notes §1853–§1856.  For a hole `H` with top admissible column `k` (`B_k ≤ H < B_(k+2)`, `H ≡ B_k mod 2`) put
`t = (H − B_k)/2 < 2·3^k ≤ B_(k+2)`.  `T_descent` applies at `k` unless `B_(k+1) ≤ t` and `t ≢ k (mod 2)`:

* `nonroot_descent` : outside that **root window** (`H ≥ B_(k+2) − 3^k − 1` and the parity condition), the quotient `t` is a
  hole — every non-root hole descends.  (Lower columns of the same parity never satisfy the size condition, so roots are
  exactly the holes in the root windows.)
* `downgap_column` : the CERT21-orientation half-gaps `D(c; x, y) = (2^x + 1 − c·3^y)/2` are closed under RB columns:
  `2H + c·3^y = 2^x + 1`, `H = 2t + B_k`, `2c'' = c·3^(y−k) + 1` ⟹ `2t + c''·3^k = 2^(x−1) + 1`.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem nonroot_descent {H k : Nat} (hole : ∀ d, ¬ InA d H) (hk1 : Bq k ≤ H) (hk2 : H < Bq (k + 2))
    (hpar : (H - Bq k) % 2 = 0)
    (hnr : ¬ (Bq (k + 1) ≤ (H - Bq k) / 2 ∧ ((H - Bq k) / 2) % 2 ≠ k % 2)) :
    ∀ d, ¬ InA d ((H - Bq k) / 2) := by
  have he : H = 2 * ((H - Bq k) / 2) + Bq k := by omega
  refine T_descent hole he ?_
  have hB2 := Bq_add_two k
  have h3 : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
  by_cases hlt : (H - Bq k) / 2 < Bq (k + 1)
  · exact Or.inl hlt
  · right
    refine ⟨by omega, ?_⟩
    rw [hB2] at hk2 ⊢
    generalize 3 ^ k = P at hk2 h3 ⊢
    omega

theorem downgap_column {c c'' x y k H t : Nat} (hx : 1 ≤ x) (hk : k ≤ y) (hH : 2 * H + c * 3 ^ y = 2 ^ x + 1)
    (ht : H = 2 * t + Bq k) (hc : 2 * c'' = c * 3 ^ (y - k) + 1) : 2 * t + c'' * 3 ^ k = 2 ^ (x - 1) + 1 := by
  have hB := two_Bq k
  have e3 : c * 3 ^ y = (2 * c'' - 1) * 3 ^ k := by
    have : c * 3 ^ (y - k) = 2 * c'' - 1 := by omega
    rw [← this, mul_assoc, ← Nat.pow_add]; congr 2; omega
  have e2 : 2 ^ x = 2 * 2 ^ (x - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hc1 : 1 ≤ c'' := by
    have : 1 ≤ c * 3 ^ (y - k) + 1 := by omega
    omega
  rw [e3, e2, ht] at hH
  have e4 : (2 * c'' - 1) * 3 ^ k + 3 ^ k = 2 * (c'' * 3 ^ k) := by
    have : 2 * c'' - 1 + 1 = 2 * c'' := by omega
    calc (2 * c'' - 1) * 3 ^ k + 3 ^ k = (2 * c'' - 1 + 1) * 3 ^ k := by ring
      _ = 2 * c'' * 3 ^ k := by rw [this]
      _ = 2 * (c'' * 3 ^ k) := by ring
  generalize (2 * c'' - 1) * 3 ^ k = S at hH e4
  generalize c'' * 3 ^ k = R at e4 ⊢
  generalize 3 ^ k = P at hB hH e4
  generalize 2 ^ (x - 1) = Q at hH ⊢
  omega

#print axioms nonroot_descent
#print axioms downgap_column

end RelaxedCollatz.Hole35Light
