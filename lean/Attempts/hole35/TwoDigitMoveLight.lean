import Attempts.hole35.OneDigitMoveLight

/-!
# Track `hole35`, round 476 (ledger A1000): two-digit moves between staircases — the congruence, and none for 25 ≤ k ≤ 60

Paper: notes §2081–§2084.
* `two_digit_move` : if `p ++ a :: m ++ b :: q` and `p ++ a' :: m ++ b' :: q` are staircases at `(j, k)` (any scales), then
  `D ∣ (2^a' − 2^a) + 3^(|m|+1)·(2^b' − 2^b)` in `ℤ` (the factor `3^|p|` cancels since `D` is prime to 3).
Normalising the powers of two gives `D ∣ F = ±2^g(2^(d₁) − 1) ± 3^e 2^c (2^(d₂) − 1)` with `g·c = 0`; at low scales the
digit caps `3^pos·2^digit ≤ cOf < 3^k` give `g + d₁ ≤ j`, `c + d₂ ≤ ⌊(k − e) log₂3⌋`.  Computed (exact residues): no
`F ≠ 0` with `D ∣ F` at any near-tie with `25 ≤ k ≤ 60` (incl. the best approximant (84,53)); uncapped, the uniform degenerate
family `e = k − 2`, `F = 63·3^(k−2) − 7·2^j = 7D` appears and is exactly the A996 positivity/cap case.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem two_digit_move {p m q : List Nat} {a a' b b' x x' j k : Nat} (hk : 1 ≤ k) (hjk : 2 ^ j < 3 ^ k)
    (h1 : cOf (p ++ a :: (m ++ b :: q)) = x * (3 ^ k - 2 ^ j))
    (h2 : cOf (p ++ a' :: (m ++ b' :: q)) = x' * (3 ^ k - 2 ^ j)) :
    ((3 ^ k - 2 ^ j : Nat) : ℤ) ∣ ((2 : ℤ) ^ a' - 2 ^ a) + 3 ^ (m.length + 1) * ((2 : ℤ) ^ b' - 2 ^ b) := by
  have e1 : cOf (p ++ a :: (m ++ b :: q)) = cOf p + 3 ^ p.length * (3 * (cOf m + 3 ^ m.length * (3 * cOf q + 2 ^ b)) + 2 ^ a) := by
    rw [cOf_append, show cOf (a :: (m ++ b :: q)) = 3 * cOf (m ++ b :: q) + 2 ^ a from rfl, cOf_append]; rfl
  have e2 : cOf (p ++ a' :: (m ++ b' :: q)) = cOf p + 3 ^ p.length * (3 * (cOf m + 3 ^ m.length * (3 * cOf q + 2 ^ b')) + 2 ^ a') := by
    rw [cOf_append, show cOf (a' :: (m ++ b' :: q)) = 3 * cOf (m ++ b' :: q) + 2 ^ a' from rfl, cOf_append]; rfl
  set D : Nat := 3 ^ k - 2 ^ j with hD
  have key : ((x' : ℤ) - x) * D = 3 ^ p.length * (((2 : ℤ) ^ a' - 2 ^ a) + 3 ^ (m.length + 1) * ((2 : ℤ) ^ b' - 2 ^ b)) := by
    have i1 : ((x * D : Nat) : ℤ) = ((cOf p + 3 ^ p.length * (3 * (cOf m + 3 ^ m.length * (3 * cOf q + 2 ^ b)) + 2 ^ a) : Nat) : ℤ) := by
      rw [← h1, e1]
    have i2 : ((x' * D : Nat) : ℤ) = ((cOf p + 3 ^ p.length * (3 * (cOf m + 3 ^ m.length * (3 * cOf q + 2 ^ b')) + 2 ^ a') : Nat) : ℤ) := by
      rw [← h2, e2]
    push_cast at i1 i2
    rw [sub_mul, i2, i1]; ring
  have hdvd : (D : ℤ) ∣ 3 ^ p.length * (((2 : ℤ) ^ a' - 2 ^ a) + 3 ^ (m.length + 1) * ((2 : ℤ) ^ b' - 2 ^ b)) :=
    ⟨(x' : ℤ) - x, by rw [← key]; ring⟩
  have hg : Int.gcd (D : ℤ) (3 ^ p.length : ℤ) = 1 := by
    have hc : Nat.Coprime D (3 ^ p.length) := ((D_coprime_three hk hjk).pow_left p.length).symm
    have : ((3 : ℤ) ^ p.length) = ((3 ^ p.length : Nat) : ℤ) := by push_cast; rfl
    rw [this, Int.gcd_natCast_natCast]; exact hc
  exact Int.dvd_of_dvd_mul_right_of_gcd_one hdvd hg

#print axioms two_digit_move

end RelaxedCollatz.Hole35Light
