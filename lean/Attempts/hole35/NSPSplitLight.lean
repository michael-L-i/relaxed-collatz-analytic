import Attempts.hole35.NSPTwoUnitLight

/-!
# Track `hole35`, round 420 (ledger A944): splitting NSP₁ counterexamples — the thin case is ruled out by NSP₂

Paper: notes §1937–§1940.  An NSP₁ counterexample `(s, s + 3^m)` (`s ≡ m`, `s < B_m`, both holes) with top column
`c = m − 2` of `s` writes `s = 2r + B_(m−2)`.  Row-parity makes exactly one of the two lift rescues parity-matched:
the `s`-rescue `r + 2·3^(m−4)` (column `m − 4`) when `r ≡ m`, the `x`-rescue when `r ≢ m`.

* `NSP2w` : the extended statement (no hole pair `(t, t + 2·3^n)`, `t ≡ n`, `t < 4·3^n`; census 0 vs base rate 8.05).
* `NSP2_of_NSP2w` : `NSP2w ⟹ NSP2`.
* `NSP1_thin_case` : under `NSP2w`, if `r ≡ m` and `r + 2·3^(m−4) < B_(m−2)` then `s = 2r + B_(m−2)` is a MEMBER —
  so no NSP₁ counterexample has a thin `s` (`r ≡ c`) in this range.
Surviving cases (exact obstruction, census): `r ≡ m` with `r + 2·3^(m−4) ≥ B_(m−2)`, and `r ≢ m` (non-thin `s`):
the parity-matched rescue lies above `B_(bound+2)`, `rows_auto` does not apply, and row-count failures do occur there
(16/251 and 3/4), always with the partner not a hole.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

def NSP2w : Prop :=
  ∀ t n : Nat, t % 2 = n % 2 → t < 4 * 3 ^ n → (∀ c, ¬ InA c t) → ∃ c, InA c (t + 2 * 3 ^ n)

theorem NSP2_of_NSP2w (h : NSP2w) : NSP2 := fun t n hp hs hole => h t n hp (by omega) hole

theorem NSP1_thin_case (h : NSP2w) {s m r : Nat} (hm : 5 ≤ m) (he : s = 2 * r + Bq (m - 2))
    (hpar : r % 2 = m % 2) (hr : r + 2 * 3 ^ (m - 4) < Bq (m - 2)) : ∃ c, InA c s := by
  have b4 := two_Bq (m - 4)
  have hB2 : Bq (m - 2) = 9 * Bq (m - 4) + 4 := by
    rw [show m - 2 = (m - 4) + 1 + 1 by omega]
    show 3 * (3 * Bq (m - 4) + 1) + 1 = 9 * Bq (m - 4) + 4
    ring
  rw [member_iff_RB]
  by_cases hA : ∃ c, InA c r
  · have hRr : RB r (m - 2) := member_RB_of_lt hA (by omega)
    exact ⟨m - 2, RB.step (by omega) le_rfl he hRr⟩
  · push_neg at hA
    have hy := h r (m - 4) (by omega) (by omega) hA
    have hRy : RB (r + 2 * 3 ^ (m - 4)) (m - 4) :=
      RB_of_parity hy (by rw [show m - 4 + 2 = m - 2 by omega]; exact hr) (by omega)
    have hid := lift_k2_identity r (m - 2) (by omega)
    rw [show m - 2 - 2 = m - 4 by omega] at hid
    exact ⟨m - 4, RB.step (by omega) le_rfl (by rw [he]; exact hid) hRy⟩

#print axioms NSP2_of_NSP2w
#print axioms NSP1_thin_case

end RelaxedCollatz.Hole35Light
