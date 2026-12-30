import Attempts.hole35.ComposeGenLight

/-!
# Track `hole35`, round 474 (ledger A998): one-digit moves between staircases force `D ∣ 2^d − 1`

Paper: notes §2077–§2080.  A997 asked for a rigorous version of "bounded moves between low-scale cycles do not exist" for
variable jumps `Δx`.  Case `m = 1`:

* `one_digit_move` : if `p ++ a :: q` and `p ++ a' :: q` (`a < a'`) are staircases at `(j, k)` (`cOf = x·D`, `cOf = x'·D`,
  `D = 3^k − 2^j`, `j, k ≥ 1`), then **`D ∣ 2^(a'−a) − 1`** — whatever the jump `x' − x`.
Consequences (paper / computed):
* at low scales all digits are `≤ j` (`2^head ≤ cOf < 3^k < 2^(j+1)`), so a one-digit move needs `ord_D(2) ≤ j`;
  computed: `ord_D(2) > j` at **every** lower approximant with `k ≤ 60` and `D > 1` — no one-digit moves there;
* all `k` (ineffective): `D ∣ gcd(2^d − 1, 3^k·2^(d−r) − 1)` (`r = j mod d`), a gcd of `u − 1, v − 1` for multiplicatively
  independent S-integers `u, v ≤ 9^k`; Corvaja–Zannier gives `gcd < max(u,v)^ε` for all but finitely many pairs, while
  `D ≥ 3^k·k^(−c)` (Baker) — so one-digit moves occur at only finitely many approximants.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem two_pow_mod3 : ∀ j : Nat, 2 ^ j % 3 = 1 ∨ 2 ^ j % 3 = 2 := by
  intro j
  induction j with
  | zero => left; rfl
  | succ n ih => rw [Nat.pow_succ, Nat.mul_mod]; rcases ih with h | h <;> rw [h] <;> simp

theorem D_coprime_two {j k : Nat} (hj : 1 ≤ j) (hjk : 2 ^ j < 3 ^ k) : Nat.Coprime 2 (3 ^ k - 2 ^ j) := by
  have h3k : 3 ^ k % 2 = 1 := by rw [Nat.pow_mod]; norm_num
  have h2j : 2 ^ j % 2 = 0 := by
    rw [show j = (j - 1) + 1 by omega, Nat.pow_succ]; simp
  have hD : (3 ^ k - 2 ^ j) % 2 = 1 := by omega
  unfold Nat.Coprime; rw [Nat.gcd_rec, hD]; rfl

theorem D_coprime_three {j k : Nat} (hk : 1 ≤ k) (hjk : 2 ^ j < 3 ^ k) : Nat.Coprime 3 (3 ^ k - 2 ^ j) := by
  have h3k3 : 3 ^ k % 3 = 0 := by
    rw [show k = (k - 1) + 1 by omega, Nat.pow_succ]; simp
  unfold Nat.Coprime; rw [Nat.gcd_rec]
  rcases two_pow_mod3 j with h | h
  · have hD : (3 ^ k - 2 ^ j) % 3 = 2 := by omega
    rw [hD]; rfl
  · have hD : (3 ^ k - 2 ^ j) % 3 = 1 := by omega
    rw [hD]; rfl

theorem one_digit_move {p q : List Nat} {a a' x x' j k : Nat} (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hjk : 2 ^ j < 3 ^ k) (haa : a < a')
    (h1 : cOf (p ++ a :: q) = x * (3 ^ k - 2 ^ j)) (h2 : cOf (p ++ a' :: q) = x' * (3 ^ k - 2 ^ j)) :
    (3 ^ k - 2 ^ j) ∣ 2 ^ (a' - a) - 1 := by
  set D := 3 ^ k - 2 ^ j with hD
  rw [cOf_append] at h1 h2
  have hc1 : cOf (a :: q) = 3 * cOf q + 2 ^ a := rfl
  have hc2 : cOf (a' :: q) = 3 * cOf q + 2 ^ a' := rfl
  rw [hc1] at h1; rw [hc2] at h2
  have e : 2 ^ a' = 2 ^ a * (2 ^ (a' - a) - 1) + 2 ^ a := by
    have h1' : 1 ≤ 2 ^ (a' - a) := Nat.one_le_two_pow
    rw [Nat.mul_sub, mul_one, ← Nat.pow_add, show a + (a' - a) = a' by omega]
    have : 2 ^ a ≤ 2 ^ a' := Nat.pow_le_pow_right (by norm_num) haa.le
    omega
  set T := 3 ^ p.length * (2 ^ a * (2 ^ (a' - a) - 1)) with hT
  have key : x' * D = x * D + T := by
    rw [← h1, ← h2, e, hT]; ring
  have hdvd : D ∣ T := (Nat.dvd_add_right (dvd_mul_left D x)).mp (key ▸ dvd_mul_left D x')
  rw [hT] at hdvd
  have h3 := ((D_coprime_three hk hjk).pow_left p.length).symm.dvd_of_dvd_mul_left hdvd
  exact ((D_coprime_two hj hjk).pow_left a).symm.dvd_of_dvd_mul_left h3

#print axioms D_coprime_two
#print axioms D_coprime_three
#print axioms one_digit_move

end RelaxedCollatz.Hole35Light
