import Attempts.hole35.ThinPairLight

/-!
# Track `hole35`, round 444 (ledger A968): SHARP-HIT staircases live in the high region (all levels)

Paper: notes §2009–§2012.  For a staircase `cOf e = q·(3^k − 2^j)` at a lower approximant, split `e = pre ++ h :: post`
and let `u_l` be the u-sequence value at the split (`3^|pre|·u_l = q·2^j + cOf pre`, A952) with mirror coordinate
`y = u_l / 2^h`.  Then

* `high_region` : `2^j·(y + 1) ≤ 3^k·y`, i.e. `y ≥ 2^j/(3^k − 2^j)` at **every** position of the staircase.
At a best lower approximant the threshold `2^j/(3^k − 2^j) ≈ 1/(k·log 3 − j·log 2)` is unbounded, so the staircases
SHARP-HIT needs are mirror-game cycles avoiding all small values — in particular the trivial cycle `1 ↔ 2` through which
every construction of rounds 413–442 pads (A967).
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem high_region_core {P y q j k : Nat} (hq : 0 < q) (h1 : P * (y + 1) ≤ 3 ^ k * q)
    (h2 : q * 2 ^ j ≤ P * y) : 2 ^ j * (y + 1) ≤ 3 ^ k * y := by
  have h3 : q * 2 ^ j * (y + 1) ≤ P * y * (y + 1) := Nat.mul_le_mul_right _ h2
  have h4 : P * (y + 1) * y ≤ 3 ^ k * q * y := Nat.mul_le_mul_right _ h1
  have h5 : q * (2 ^ j * (y + 1)) ≤ q * (3 ^ k * y) := by
    calc q * (2 ^ j * (y + 1)) = q * 2 ^ j * (y + 1) := by ring
      _ ≤ P * y * (y + 1) := h3
      _ = P * (y + 1) * y := by ring
      _ ≤ 3 ^ k * q * y := h4
      _ = q * (3 ^ k * y) := by ring
  exact Nat.le_of_mul_le_mul_left h5 hq

theorem high_region {pre post : List Nat} {h q j y ul : Nat} (hq : 0 < q)
    (hjk : 2 ^ j ≤ 3 ^ (pre.length + 1 + post.length))
    (hst : cOf (pre ++ h :: post) = q * (3 ^ (pre.length + 1 + post.length) - 2 ^ j))
    (hpre : 3 ^ pre.length * ul = q * 2 ^ j + cOf pre) (hy : ul = 2 ^ h * y) :
    2 ^ j * (y + 1) ≤ 3 ^ (pre.length + 1 + post.length) * y := by
  set k := pre.length + 1 + post.length with hk
  rw [cOf_append] at hst
  simp only [cOf] at hst
  have e3 : 3 ^ k = 3 ^ pre.length * 3 ^ (1 + post.length) := by rw [← Nat.pow_add]; congr 1; omega
  have hsum : 3 ^ pre.length * (2 ^ h * (y + 1)) + 3 ^ pre.length * (3 * cOf post) = q * 3 ^ k := by
    have hq2 : q * 2 ^ j ≤ q * 3 ^ k := Nat.mul_le_mul_left _ hjk
    have hst' : cOf pre + 3 ^ pre.length * (3 * cOf post + 2 ^ h) = q * 3 ^ k - q * 2 ^ j := by
      rw [hst, Nat.mul_sub]
    have : 3 ^ pre.length * ul + 3 ^ pre.length * (3 * cOf post + 2 ^ h) = q * 3 ^ k := by omega
    rw [hy] at this
    calc 3 ^ pre.length * (2 ^ h * (y + 1)) + 3 ^ pre.length * (3 * cOf post)
        = 3 ^ pre.length * (2 ^ h * y) + 3 ^ pre.length * (3 * cOf post + 2 ^ h) := by ring
      _ = q * 3 ^ k := this
  have h1 : (3 ^ pre.length * 2 ^ h) * (y + 1) ≤ 3 ^ k * q := by
    have := hsum
    calc (3 ^ pre.length * 2 ^ h) * (y + 1) = 3 ^ pre.length * (2 ^ h * (y + 1)) := by ring
      _ ≤ 3 ^ pre.length * (2 ^ h * (y + 1)) + 3 ^ pre.length * (3 * cOf post) := Nat.le_add_right _ _
      _ = q * 3 ^ k := hsum
      _ = 3 ^ k * q := by ring
  have h2 : q * 2 ^ j ≤ (3 ^ pre.length * 2 ^ h) * y := by
    calc q * 2 ^ j ≤ 3 ^ pre.length * ul := by omega
      _ = (3 ^ pre.length * 2 ^ h) * y := by rw [hy]; ring
  exact high_region_core hq h1 h2

#print axioms high_region_core
#print axioms high_region

end RelaxedCollatz.Hole35Light
