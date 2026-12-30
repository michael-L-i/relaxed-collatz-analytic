import Attempts.hole35.TransferChainLight

/-!
# Track `hole35`, round 436 (ledger A960): minus families are not reachable by transfers — the exact obstruction

Paper: notes §1997–§2000.  Prepending a head digit `h = s + a − 1` to a minus point `2z + w·2^s = K·3^v + 1` gives
`2Y + (3w − 2^a)·2^s = K·3^(v+1) + 1` when `2^a < 3w` (`minus_transfer`); a plus point stays plus (A958).  With the head
cap `a ≥ 1` (the minus-1 family has head `≤ s`), the only minus family reachable from `w = 1` is `3 − 2 = 1`
(`minus_from_one`).  So every minus family `w ≠ 1` needs its own base and closes only above it (`no_line_lowering`).
Census (A960): all 22 minus-line holes are non-roots and are exactly the MR/SHARP-HIT holes (odd `|W| = 1`) and all
β < 1 thin holes (`i = 2–4`, large `|W|`) — the families C-R2 needs.  The plus-line theorems (A957–A959) are disjoint
from them.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem minus_transfer {K w z R H s v a : Nat} (ha : 1 ≤ s + a - 1) (hH : H ≤ s + a - 1) (hsa : 1 ≤ a)
    (hlt : 2 ^ a < 3 * w) (hr : Rep z R H) (hz : 2 * z + w * 2 ^ s = K * 3 ^ v + 1) :
    Rep (3 * z + (2 ^ (s + a - 1) - 1)) (R + 1) (s + a - 1) ∧
    2 * (3 * z + (2 ^ (s + a - 1) - 1)) + (3 * w - 2 ^ a) * 2 ^ s = K * 3 ^ (v + 1) + 1 := by
  refine ⟨rep_cons hr hH ha, ?_⟩
  have e1 : 2 ^ (s + a) = 2 * 2 ^ (s + a - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have e2 : (3 * w - 2 ^ a) * 2 ^ s + 2 ^ (s + a) = 3 * (w * 2 ^ s) := by
    rw [Nat.pow_add, Nat.sub_mul]
    have : 2 ^ a * 2 ^ s ≤ 3 * w * 2 ^ s := Nat.mul_le_mul_right _ (by omega)
    have h2 : 2 ^ s * 2 ^ a = 2 ^ a * 2 ^ s := by ring
    rw [h2]; rw [show 3 * (w * 2 ^ s) = 3 * w * 2 ^ s by ring]; omega
  have e3 : K * 3 ^ (v + 1) = 3 * (K * 3 ^ v) := by rw [Nat.pow_succ]; ring
  have hp : 1 ≤ 2 ^ (s + a - 1) := Nat.one_le_two_pow
  rw [e3]
  rw [e1] at e2
  generalize 2 ^ (s + a - 1) = P at hp e2 ⊢
  generalize (3 * w - 2 ^ a) * 2 ^ s = M at e2 ⊢
  generalize w * 2 ^ s = A at hz e2
  generalize K * 3 ^ v = Q at hz ⊢
  omega

/-- From the minus-1 family (head cap `a ≥ 1`) only the minus-1 family is reachable. -/
theorem minus_from_one {a : Nat} (hsa : 1 ≤ a) (hlt : 2 ^ a < 3 * 1) : 3 * 1 - 2 ^ a = 1 := by
  have h2 : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hsa
  omega

#print axioms minus_transfer
#print axioms minus_from_one

end RelaxedCollatz.Hole35Light
