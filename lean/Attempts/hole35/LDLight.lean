import Attempts.hole35.LPLight

/-!
# Track `hole35`, round 429 (ledger A953): no line-lowering moves — twisted walks never return to a general line

Paper: notes §1969–§1972.  A twisted staircase step `(j, k)` changes the line coordinate by `j − k` (A949–A951).
With `u_0 = q·2^j`, `3u_(l+1) = u_l + 2^(e_l)`, `cOf e = q(3^k − 2^j)` gives `u_k = q`, and `lp_core` (A952)
gives `2^k·q ≤ q·2^j`.

* `no_line_lowering` : `cOf e = q·(3^k − 2^j)` (`2^j ≤ 3^k`), `e` nonincreasing of length `k`, and the natural cap
  `2^x ∣ q·2^j` for `x ∈ e` (e.g. digits `≤ j`) ⟹ `k ≤ j`.
So every capped twisted move has `j ≥ k`: the line coordinate never decreases, and (by `LP`) stays fixed only when
`w·2^s ∈ {1, 2}`.  (CORRECTION, same round: this does NOT put general lines out of reach — single raising moves
`(k+δ, k)` with `δ ≥ 2` exist for all large `k` for some `w > 1`, e.g. `w = 5`, `δ = 2`; see notes A953.)
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem no_line_lowering {e : List Nat} {j k q : Nat} (hp : e.Pairwise (· ≥ ·)) (hlen : e.length = k)
    (hjk : 2 ^ j ≤ 3 ^ k) (hq0 : 0 < q) (hcap : ∀ x ∈ e, 2 ^ x ∣ q * 2 ^ j)
    (hq : cOf e = q * (3 ^ k - 2 ^ j)) : k ≤ j := by
  have heq : 3 ^ e.length * q = q * 2 ^ j + cOf e := by
    rw [hlen, hq, Nat.mul_sub, mul_comm (3 ^ k) q]
    have : q * 2 ^ j ≤ q * 3 ^ k := Nat.mul_le_mul_left _ hjk
    omega
  obtain ⟨hle, -⟩ := lp_core e hp (q * 2 ^ j) q (Nat.mul_pos hq0 (Nat.two_pow_pos j)) hcap heq
  rw [hlen, mul_comm q (2 ^ j)] at hle
  have h2 : 2 ^ k ≤ 2 ^ j := Nat.le_of_mul_le_mul_right hle hq0
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h2

/-- Digits `≤ j` is the iterable cap (A949): then no move lowers the line. -/
theorem no_line_lowering_cap {e : List Nat} {j k q : Nat} (hp : e.Pairwise (· ≥ ·)) (hlen : e.length = k)
    (hjk : 2 ^ j ≤ 3 ^ k) (hq0 : 0 < q) (hcap : ∀ x ∈ e, x ≤ j) (hq : cOf e = q * (3 ^ k - 2 ^ j)) : k ≤ j :=
  no_line_lowering hp hlen hjk hq0 (fun x hx => Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 (hcap x hx)) q) hq

#print axioms no_line_lowering
#print axioms no_line_lowering_cap

end RelaxedCollatz.Hole35Light
