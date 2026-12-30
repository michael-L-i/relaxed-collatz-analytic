import Attempts.hole35.StairRaiseLight

/-!
# Track `hole35`, round 426 (ledger A950): every hole lies on a generalized two-unit line `ζ = 3^c + 2^i·w`

Paper: notes §1961–§1964.  The main branch of the hole tree (offset-0 opposite-parity children, A942) climbs one
column per step (census 181/181).  Along such a chain `t_(i+1) = 2t_i + B_(k+i)`:

* `gen_line_zeta` : `2t_i − 1 = 3^(k+i) + 2^i·w` with the INTEGER `w = (2t_0 − 1) − 3^k` fixed (it may be negative; stated additively in ℕ:
  `2t_i + 2^i·3^k + 2^i = 3^(k+i) + 2^i·2t_0 + 1`).  Two-unit lines (A938–A949) are `w = 2^b`; `w = −2^b` gives the MR / UP half-gap lines `ζ = 3^c − 2^b` (SHARP-HIT objects).
* `gen_line_descent` : if `t_(i+1)` is a hole and `t_i < B_(k+i+1)` (below the root window), `t_i` is a hole — so on
  every generalized line the holes form initial segments above a root, as on two-unit lines.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

/-- The chain `t (i+1) = 2 t i + B (k + i)`. -/
def chainT (t0 k : Nat) : Nat → Nat
  | 0 => t0
  | i + 1 => 2 * chainT t0 k i + Bq (k + i)

theorem gen_line_zeta (t0 k : Nat) : ∀ i,
    2 * chainT t0 k i + 2 ^ i * 3 ^ k + 2 ^ i = 3 ^ (k + i) + 2 ^ i * (2 * t0) + 1 := by
  intro i
  induction i with
  | zero => simp [chainT]; omega
  | succ i ih =>
    simp only [chainT]
    have hB := two_Bq (k + i)
    have e1 : 3 ^ (k + (i + 1)) = 3 * 3 ^ (k + i) := by
      rw [show k + (i + 1) = (k + i) + 1 by ring, Nat.pow_succ]; ring
    have e2 : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ]; ring
    rw [e1, e2, show 2 * 2 ^ i * 3 ^ k = 2 * (2 ^ i * 3 ^ k) by ring,
      show 2 * 2 ^ i * (2 * t0) = 2 * (2 ^ i * (2 * t0)) by ring]
    generalize 3 ^ (k + i) = T at ih hB ⊢
    generalize 2 ^ i * 3 ^ k = U at ih ⊢
    generalize 2 ^ i * (2 * t0) = Q at ih ⊢
    omega

theorem gen_line_descent {t0 k i : Nat} (hlt : chainT t0 k i < Bq (k + i + 1))
    (hole : ∀ c, ¬ InA c (chainT t0 k (i + 1))) : ∀ c, ¬ InA c (chainT t0 k i) :=
  T_descent hole rfl (Or.inl hlt)

#print axioms gen_line_zeta
#print axioms gen_line_descent

end RelaxedCollatz.Hole35Light
