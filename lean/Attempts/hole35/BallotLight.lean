import Attempts.hole35.TwoDigitMoveLight

/-!
# Track `hole35`, round 478 (ledger A1002): the ballot form of relaxed cycles — the minimum is the unique ballot point

Paper: notes §2085–§2088.  Direct attack on the existence wall via a canonical form for cycles.

* `min_prefix` : if `x ⇝ y` is a relaxed path with `b ≥ 1` triplings and `h` halvings and `x ≤ y`, then `2^h < 3^b`.
  Read from its minimum, a cycle is a **ballot sequence**: every proper prefix is lower-type (`2^h < 3^b`).
* `ballot_unique` : at a best lower approximant `(j, k)`, two legs `x ⇝ y` `(b, h₁)` and `y ⇝ x` `(k − b, j − h₁)` with
  `1 ≤ b < k` cannot both be lower-type.  Hence **each cycle has exactly one ballot point — its minimum — determined
  by the move pattern alone** (Spitzer's cycle lemma, made exact by bestness), and for any other element `y` the leg
  `y ⇝ min` is upper-type (`2^(h₂) > 3^a`).
So cycles at a best approximant ↔ ballot patterns `(k` triplings, `j` halvings`)` with `D ∣ C(pattern)` and 2-adic legality;
the minimum is `C/D`.  Existence at the low scale `x` is exactly a ballot pattern with `C = x·D` — the wall, now in
canonical (rotation-free) form.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem min_prefix {x y b h : Nat} (hr : RR x y b h) (hxy : x ≤ y) (hb : 1 ≤ b) (hx : 0 < x) :
    2 ^ h < 3 ^ b := by
  obtain ⟨C, hC, hlo, -⟩ := path_formula hr
  have hB : 1 ≤ Bq b := by
    have h2 := two_Bq b
    have : 3 ≤ 3 ^ b := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) hb
    omega
  have h1 : x * 2 ^ h ≤ y * 2 ^ h := Nat.mul_le_mul_right _ hxy
  have h2 : x * 2 ^ h < x * 3 ^ b := by rw [mul_comm x (3 ^ b)]; omega
  exact Nat.lt_of_mul_lt_mul_left h2

theorem ballot_unique {j k b a h₁ h₂ : Nat}
    (hbest : ∀ b' h, 1 ≤ b' → b' < k → 2 ^ h < 3 ^ b' → 3 ^ k * 2 ^ h ≤ 3 ^ b' * 2 ^ j)
    (hab : b + a = k) (hh : h₁ + h₂ = j) (hb : 1 ≤ b) (hbk : b < k)
    (l1 : 2 ^ h₁ < 3 ^ b) (l2 : 2 ^ h₂ < 3 ^ a) : False := by
  have hB := hbest b h₁ hb hbk l1
  rw [← hab, ← hh, pow_add, pow_add] at hB
  have : 3 ^ b * (2 ^ h₁ * 2 ^ h₂) < 3 ^ b * (2 ^ h₁ * 3 ^ a) :=
    Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left l2 (Nat.two_pow_pos _)) (by positivity)
  nlinarith

#print axioms min_prefix
#print axioms ballot_unique

end RelaxedCollatz.Hole35Light
