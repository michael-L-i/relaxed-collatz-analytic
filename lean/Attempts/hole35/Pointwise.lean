import Attempts.win3.Win3
import Attempts.capjump.CapJump

/-!
# Track `hole35`, round 5: bounded-carry automata, pointwise versus uniform

`CapJump.InFH μ k D`: `D ∈ F_k` by a derivation whose partial Horner states stay below `μ·3^level`
(a top-down automaton with carry bound `μ`).  The uniform statement `HeightWin μ` fails for every
`μ ≤ 128` tried (A387), at the chain targets `11·3^b + 2^v` (least carry 64, then 256 at b = 19, 21, 24).

* `chain_cell_large`: `11·3^b + 2^v` is a cell `2^h - 3^(b+2) n` of `n` only if `2^v ≤ 9n + 11`
  (2-adic: `2^v ∣ 3^b (11 + 9n)`).  The hard chain targets have `2^v` close to `3^b`, so they are cells
  only of `n` exponentially large in the level.
* `coverage_of_pointwise_height`: the conjecture follows if, for some `N → ∞` and a FIXED carry bound
  `μ`, every class-window cell of every `n ≤ N(k)` (`n ≡ 5 mod 8`) is height-`μ` derivable.  By
  `chain_cell_large` this pointwise hypothesis never asks about the hard chain targets once
  `N(k) < (2^v - 11)/9`, unlike `HeightWin μ`.
-/

namespace RelaxedCollatz.Hole35

open RelaxedCollatz RelaxedCollatz.Dbns

theorem chain_cell_large {b v n h : ℕ} (hcell : 11 * 3 ^ b + 2 ^ v + 3 ^ (b + 2) * n = 2 ^ h) :
    2 ^ v ≤ 9 * n + 11 := by
  have hvh : v ≤ h := by
    by_contra hh; push Not at hh
    have : 2 ^ h < 2 ^ v := Nat.pow_lt_pow_right (by norm_num) hh
    have : 0 < 11 * 3 ^ b := by positivity
    omega
  have h1 : 2 ^ v ∣ 3 ^ b * (11 + 9 * n) := by
    have e : 3 ^ b * (11 + 9 * n) = 2 ^ h - 2 ^ v := by
      have h9 : 3 ^ (b + 2) = 9 * 3 ^ b := by rw [pow_add]; ring
      rw [h9] at hcell
      have e' : 3 ^ b * (11 + 9 * n) + 2 ^ v = 2 ^ h := by linarith [hcell]
      omega
    rw [e]
    exact Nat.dvd_sub (pow_dvd_pow 2 hvh) dvd_rfl
  have hcop : Nat.Coprime (2 ^ v) (3 ^ b) := by
    apply Nat.Coprime.pow; norm_num
  have h2 : 2 ^ v ∣ 11 + 9 * n := hcop.dvd_of_dvd_mul_left h1
  have := Nat.le_of_dvd (by omega) h2
  omega

/-- **Pointwise bounded-carry criterion.** -/
theorem coverage_of_pointwise_height (μ M0 : ℕ) (N : ℕ → ℕ) (hN : ∀ n, ∃ k0, ∀ k, k0 ≤ k → n ≤ N k)
    (H : ∀ k, 4 ≤ k → ∀ D, 3 ^ k < D → M0 * D < (M0 + 1) * 3 ^ k →
      (∃ n h, n % 8 = 5 ∧ n ≤ N k ∧ D + 3 ^ k * n = 2 ^ h) → CapJump.InFH μ k D) :
    RelaxedCoverage :=
  Win3.coverage_of_winCover3_small M0 N hN
    (fun k hk D h1 h2 hc => CapJump.InFH.inF (H k hk D h1 h2 hc))

#print axioms chain_cell_large
#print axioms coverage_of_pointwise_height

end RelaxedCollatz.Hole35
