import Attempts.hole35.MersenneTightLight

/-!
# Track `hole35`, round 397 (ledger A921): the CERT21 offset in gap form — the mirror of SHARP-HIT

Paper: notes §1845–§1848.  `CERT21RB` (round 313, `relaxedCoverage_of_CERT21RB`) asks, for every `N ≡ 21 (mod 32)`, for
a cell `2·D1 + 17·3^m + 27·3^m·N = 2^h` (`D1 ≡ 0 mod 4`, `2·3^m < D1 < 3.5·3^m`) whose offset `δ = D1/4 − B_m` is a member
(`RB … r`).  With `K = 27N + 21`:

* `cert21_gap_form` : `8δ + K·3^m = 2^h + 4`, i.e. `2δ + (K/4)·3^m = 2^(h−2) + 1` — the half-gap between `2^(h−2)` and
  `(K/4)·3^m`.  Compare `excess_gap_form` (A920): `2M + 2^(a+1) = 3^v + 1`.  The coverage core and the Mersenne-return
  line are both hole-avoidance for half-gaps between powers of `2` and (scaled) powers of `3`, with the roles of 2 and 3
  exchanged; CERT21 is EXISTENTIAL (one cell per `N`), SHARP-HIT UNIVERSAL (every tight `a`).
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem cert21_gap_form {N m h D1 : Nat} (hcell : 2 * D1 + 17 * 3 ^ m + 27 * 3 ^ m * N = 2 ^ h)
    (h4 : D1 % 4 = 0) (hlo : 2 * 3 ^ m < D1) :
    8 * (D1 / 4 - Bq m) + 3 ^ m * (27 * N + 21) = 2 ^ h + 4 := by
  have hB := two_Bq m
  obtain ⟨E, rfl⟩ : ∃ E, D1 = 4 * E := ⟨D1 / 4, by omega⟩
  rw [show 4 * E / 4 = E by omega]
  have e : 3 ^ m * (27 * N + 21) = 27 * 3 ^ m * N + 21 * 3 ^ m := by ring
  rw [e]
  generalize 27 * 3 ^ m * N = R at hcell ⊢
  generalize 3 ^ m = P at hcell hB hlo ⊢
  generalize 2 ^ h = H at hcell ⊢
  omega

/-- Control: `N = 21` (`K = 588`) has the cell `m = 27`, `h = 52` (`3^27·588 < 2^52 < 3^27·591`); its offset satisfies the
gap identity. -/
example : 8 * ((2 ^ 52 - 17 * 3 ^ 27 - 27 * 3 ^ 27 * 21) / 2 / 4 - Bq 27) + 3 ^ 27 * (27 * 21 + 21) = 2 ^ 52 + 4 := by
  decide

#print axioms cert21_gap_form

end RelaxedCollatz.Hole35Light
