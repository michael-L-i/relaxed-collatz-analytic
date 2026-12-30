import Attempts.hole35.OffRayLight

/-!
# Track `hole35`, round 362 (ledger A886): the negative-point trap, engine of the bounded-overshoot obstruction

Paper: notes §1711–§1714.  If `n ≡ −Q (mod 2^H)` with `Q ≥ 1`, a forward relaxed walk with `H` halvings acts on `n`
exactly as on the negative integer `−Q`, whose orbit stays negative.  Hence its ratio is `≥ 1/Q` and its end value is
`≥ n/Q` (`neg_trap`, `neg_trap_value`).  `Q = 1` is the Terras class (`TerrasLight.terras_no_descent`).

Use (notes §1712): when `v*(k)` is 2-adically close to `ν∞` (`3^(ν∞+1) = −7`), every off-ray end point `3^v − b'` of
`2^k − 1` is `≡ −(7·3^(v−v*−1) + b')` modulo a high power of 2, so continuations of bounded depth are trapped.

* `neg_trap`, `neg_trap_value`.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

/-- **Negative-point trap.**  A walk with `v` triplings and `H` halvings from `n ≡ −Q (mod 2^H)` has
`2^H ≤ 3^v Q` (ratio `≥ 1/Q`) and `3^v n ≤ 2^H m`. -/
theorem neg_trap {n m v H : Nat} (hs : Steps n m v H) :
    ∀ Q : Nat, 1 ≤ Q → 2 ^ H ∣ n + Q → 2 ^ H ≤ 3 ^ v * Q ∧ 3 ^ v * n ≤ 2 ^ H * m := by
  induction hs with
  | refl n =>
    intro Q hQ _
    simp only [Nat.pow_zero, Nat.one_mul]
    exact ⟨hQ, le_refl n⟩
  | @triple n m v H _ ih =>
    intro Q hQ hd
    have hd' : 2 ^ H ∣ (3 * n + 1) + (3 * Q - 1) := by
      have e : (3 * n + 1) + (3 * Q - 1) = 3 * (n + Q) := by omega
      rw [e]; exact Dvd.dvd.mul_left hd 3
    obtain ⟨h1, h2⟩ := ih (3 * Q - 1) (by omega) hd'
    have e3 : 3 ^ (v + 1) = 3 * 3 ^ v := by rw [Nat.pow_succ]; ring
    constructor
    · have : 3 ^ v * (3 * Q - 1) ≤ 3 ^ v * (3 * Q) := Nat.mul_le_mul_left _ (by omega)
      calc 2 ^ H ≤ 3 ^ v * (3 * Q - 1) := h1
        _ ≤ 3 ^ v * (3 * Q) := this
        _ = 3 ^ (v + 1) * Q := by rw [e3]; ring
    · have : 3 ^ (v + 1) * n ≤ 3 ^ v * (3 * n + 1) := by rw [e3]; nlinarith [Nat.one_le_pow v 3 (by norm_num)]
      exact this.trans h2
  | @half n m v H hpar _ ih =>
    intro Q hQ hd
    obtain ⟨c, hc⟩ := hd
    have e2 : 2 ^ (H + 1) = 2 * 2 ^ H := by rw [Nat.pow_succ]; ring
    rw [e2, Nat.mul_assoc] at hc
    have hQe : Q % 2 = 0 := by
      generalize 2 ^ H * c = E at hc
      omega
    have hd' : 2 ^ H ∣ n / 2 + Q / 2 := by
      refine ⟨c, ?_⟩
      generalize 2 ^ H * c = E at hc ⊢
      omega
    obtain ⟨h1, h2⟩ := ih (Q / 2) (by omega) hd'
    rw [e2]
    constructor
    · have : 3 ^ v * Q = 2 * (3 ^ v * (Q / 2)) := by
        have : Q = 2 * (Q / 2) := by omega
        conv_lhs => rw [this]
        ring
      omega
    · have : 3 ^ v * n = 2 * (3 ^ v * (n / 2)) := by
        have : n = 2 * (n / 2) := by omega
        conv_lhs => rw [this]
        ring
      calc 3 ^ v * n = 2 * (3 ^ v * (n / 2)) := this
        _ ≤ 2 * (2 ^ H * m) := Nat.mul_le_mul_left 2 h2
        _ = 2 * 2 ^ H * m := by ring

/-- **Value form**: under the trap hypothesis the end value is at least `n / Q`. -/
theorem neg_trap_value {n m v H Q : Nat} (hs : Steps n m v H) (hQ : 1 ≤ Q) (hd : 2 ^ H ∣ n + Q) : n ≤ Q * m := by
  obtain ⟨h1, h2⟩ := neg_trap hs Q hQ hd
  have hp : 0 < 3 ^ v := by positivity
  have : 3 ^ v * n ≤ 3 ^ v * (Q * m) :=
    calc 3 ^ v * n ≤ 2 ^ H * m := h2
      _ ≤ 3 ^ v * Q * m := Nat.mul_le_mul_right m h1
      _ = 3 ^ v * (Q * m) := by ring
  exact Nat.le_of_mul_le_mul_left this hp

/-- `Q = 1` recovers the Terras statement: from `n ≡ −1 (mod 2^H)` no walk with `H` halvings descends. -/
example {n m v H : Nat} (hs : Steps n m v H) (hd : 2 ^ H ∣ n + 1) : n ≤ m := by
  simpa using neg_trap_value hs (le_refl 1) hd

#print axioms neg_trap
#print axioms neg_trap_value

end RelaxedCollatz.Hole35Light
