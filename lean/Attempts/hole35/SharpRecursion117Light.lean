import Attempts.hole35.SharpRecursionLight

/-!
# Track `hole35`, round 405 (ledger A929): the companion recursion `(11, 7)` for the chain bottoms

Paper: notes §1877–§1880.  `sharp_recursion` (A928) is the step `(Δa, Δv) = (3, 2)` from `3^2 − 2^3 = 1 = 2^(−2)(1 + 3)`.
At the chain bottoms (tight, `r' ∈ [2, 2.25)`) it is unavailable.  The next step comes from `3^7 − 2^11 = 139` and the
staircase `139·2^6 = 2^12 + 3·2^8 + 9·2^8 + 27·2^4 + 81·2^2 + 243 + 729`:

`M(a, v) = 3^7·M(a−11, v−7) + Σ_{i<7} 3^i (2^(a−d_i) − 1)` with offsets `d = (5, 9, 9, 13, 15, 17, 17)`.

* `sharp_recursion_11_7` : if `M' = M(a−11, v−7) ∈ A` and `M' + 1 < 2^(a−16)` (all digits `≤ a − 17`, i.e. target
  `r' < 33/16`), then `M(a, v) ∈ A`.  Found in the actual representations of the bottoms `29 → 18`, `48 → 37`.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

set_option maxHeartbeats 2000000 in
theorem sharp_11_7_identity {a v M M' : Nat} (ha : 17 ≤ a) (hv : 7 ≤ v)
    (hM : 2 * M + 2 ^ (a + 1) = 3 ^ v + 1) (hM' : 2 * M' + 2 ^ (a - 10) = 3 ^ (v - 7) + 1) :
    M = 3 * (3 * (3 * (3 * (3 * (3 * (3 * M' + (2 ^ (a - 17) - 1)) + (2 ^ (a - 17) - 1)) + (2 ^ (a - 15) - 1))
      + (2 ^ (a - 13) - 1)) + (2 ^ (a - 9) - 1)) + (2 ^ (a - 9) - 1)) + (2 ^ (a - 5) - 1) := by
  have e3 : 3 ^ v = 2187 * 3 ^ (v - 7) := by
    rw [show v = (v - 7) + 7 by omega, Nat.pow_add]; norm_num; ring
  have p1 : 2 ^ (a + 1) = 262144 * 2 ^ (a - 17) := by rw [show a + 1 = (a - 17) + 18 by omega, Nat.pow_add]; ring
  have p2 : 2 ^ (a - 10) = 128 * 2 ^ (a - 17) := by rw [show a - 10 = (a - 17) + 7 by omega, Nat.pow_add]; ring
  have p3 : 2 ^ (a - 15) = 4 * 2 ^ (a - 17) := by rw [show a - 15 = (a - 17) + 2 by omega, Nat.pow_add]; ring
  have p4 : 2 ^ (a - 13) = 16 * 2 ^ (a - 17) := by rw [show a - 13 = (a - 17) + 4 by omega, Nat.pow_add]; ring
  have p5 : 2 ^ (a - 9) = 256 * 2 ^ (a - 17) := by rw [show a - 9 = (a - 17) + 8 by omega, Nat.pow_add]; ring
  have p6 : 2 ^ (a - 5) = 4096 * 2 ^ (a - 17) := by rw [show a - 5 = (a - 17) + 12 by omega, Nat.pow_add]; ring
  have hq : 1 ≤ 2 ^ (a - 17) := Nat.one_le_two_pow
  rw [e3, p1] at hM; rw [p2] at hM'
  rw [p3, p4, p5, p6]
  generalize 3 ^ (v - 7) = P at hM hM'
  generalize 2 ^ (a - 17) = Q at hM hM' hq ⊢
  obtain ⟨R, rfl⟩ : ∃ R, Q = R + 1 := ⟨Q - 1, by omega⟩
  have s1 : R + 1 - 1 = R := by clear hM hM' hq; omega
  have s3 : 4 * (R + 1) - 1 = 4 * R + 3 := by clear hM hM' hq; omega
  have s4 : 16 * (R + 1) - 1 = 16 * R + 15 := by clear hM hM' hq; omega
  have s5 : 256 * (R + 1) - 1 = 256 * R + 255 := by clear hM hM' hq; omega
  have s6 : 4096 * (R + 1) - 1 = 4096 * R + 4095 := by clear hM hM' hq; omega
  rw [s1, s3, s4, s5, s6]
  omega

theorem sharp_recursion_11_7 {a v M M' c : Nat} (ha : 17 ≤ a) (hv : 7 ≤ v)
    (hM : 2 * M + 2 ^ (a + 1) = 3 ^ v + 1) (hM' : 2 * M' + 2 ^ (a - 10) = 3 ^ (v - 7) + 1)
    (hsmall : M' + 1 < 2 ^ (a - 16)) (hA : InA c M') : ∃ c, InA c M := by
  have key := sharp_11_7_identity ha hv hM hM'
  obtain ⟨l, hp, -, hm⟩ := hA
  have h17 : InA (a - 17) M' := by
    refine ⟨l, hp, fun y hy => ?_, hm⟩
    have h1 := top_le l hp y hy
    rw [hm] at h1
    by_contra hc
    have : 2 ^ (a - 16) ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  -- build the seven digits from the inside: a−17, a−17, a−15, a−13, a−9, a−9, a−5
  have y1 := prepend_digit h17
  have y2 := prepend_digit y1
  have y3 := prepend_digit (y2.mono (show a - 17 ≤ a - 15 by omega))
  have y4 := prepend_digit (y3.mono (show a - 15 ≤ a - 13 by omega))
  have y5 := prepend_digit (y4.mono (show a - 13 ≤ a - 9 by omega))
  have y6 := prepend_digit y5
  have y7 := prepend_digit (y6.mono (show a - 9 ≤ a - 5 by omega))
  exact ⟨a - 5, key ▸ y7⟩

/-- Control: `b = 29` (`v = 19`) from `M(18, 12)`; `M(18,12) = 3577`, `M(29, 19) = 44259822`. -/
example : 2 * 44259822 + 2 ^ (29 + 1) = 3 ^ 19 + 1 ∧ 2 * 3577 + 2 ^ (29 - 10) = 3 ^ (19 - 7) + 1 ∧
    3577 + 1 < 2 ^ (29 - 16) := by decide

#print axioms sharp_recursion_11_7

set_option maxHeartbeats 2000000 in
/-- **Improved `(11, 7)` step**: the minimal staircase `139·2^3 = 2^3 + 3·2 + 9·2 + 27 + 81 + 243 + 729` gives digits
`(a−11, a−13, a−13, a−14, a−14, a−14, a−14)`; the cap condition is only `M' + 1 < 2^(a−13)` (target `r' < 2.5`). -/
theorem sharp_11_7b_identity {a v M M' : Nat} (ha : 14 ≤ a) (hv : 7 ≤ v)
    (hM : 2 * M + 2 ^ (a + 1) = 3 ^ v + 1) (hM' : 2 * M' + 2 ^ (a - 10) = 3 ^ (v - 7) + 1) :
    M = 3 * (3 * (3 * (3 * (3 * (3 * (3 * M' + (2 ^ (a - 14) - 1)) + (2 ^ (a - 14) - 1)) + (2 ^ (a - 14) - 1))
      + (2 ^ (a - 14) - 1)) + (2 ^ (a - 13) - 1)) + (2 ^ (a - 13) - 1)) + (2 ^ (a - 11) - 1) := by
  have e3 : 3 ^ v = 2187 * 3 ^ (v - 7) := by
    rw [show v = (v - 7) + 7 by omega, Nat.pow_add]; norm_num; ring
  have p1 : 2 ^ (a + 1) = 32768 * 2 ^ (a - 14) := by rw [show a + 1 = (a - 14) + 15 by omega, Nat.pow_add]; ring
  have p2 : 2 ^ (a - 10) = 16 * 2 ^ (a - 14) := by rw [show a - 10 = (a - 14) + 4 by omega, Nat.pow_add]; ring
  have p3 : 2 ^ (a - 13) = 2 * 2 ^ (a - 14) := by rw [show a - 13 = (a - 14) + 1 by omega, Nat.pow_add]; ring
  have p4 : 2 ^ (a - 11) = 8 * 2 ^ (a - 14) := by rw [show a - 11 = (a - 14) + 3 by omega, Nat.pow_add]; ring
  have hq : 1 ≤ 2 ^ (a - 14) := Nat.one_le_two_pow
  rw [e3, p1] at hM; rw [p2] at hM'
  rw [p3, p4]
  generalize 3 ^ (v - 7) = P at hM hM'
  generalize 2 ^ (a - 14) = Q at hM hM' hq ⊢
  obtain ⟨R, rfl⟩ : ∃ R, Q = R + 1 := ⟨Q - 1, by omega⟩
  have s1 : R + 1 - 1 = R := by clear hM hM' hq; omega
  have s2 : 2 * (R + 1) - 1 = 2 * R + 1 := by clear hM hM' hq; omega
  have s3 : 8 * (R + 1) - 1 = 8 * R + 7 := by clear hM hM' hq; omega
  rw [s1, s2, s3]
  omega

theorem sharp_recursion_11_7b {a v M M' c : Nat} (ha : 14 ≤ a) (hv : 7 ≤ v)
    (hM : 2 * M + 2 ^ (a + 1) = 3 ^ v + 1) (hM' : 2 * M' + 2 ^ (a - 10) = 3 ^ (v - 7) + 1)
    (hsmall : M' + 1 < 2 ^ (a - 13)) (hA : InA c M') : ∃ c, InA c M := by
  have key := sharp_11_7b_identity ha hv hM hM'
  obtain ⟨l, hp, -, hm⟩ := hA
  have h14 : InA (a - 14) M' := by
    refine ⟨l, hp, fun y hy => ?_, hm⟩
    have h1 := top_le l hp y hy
    rw [hm] at h1
    by_contra hc
    have : 2 ^ (a - 13) ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have y1 := prepend_digit h14
  have y2 := prepend_digit y1
  have y3 := prepend_digit y2
  have y4 := prepend_digit y3
  have y5 := prepend_digit (y4.mono (show a - 14 ≤ a - 13 by omega))
  have y6 := prepend_digit y5
  have y7 := prepend_digit (y6.mono (show a - 13 ≤ a - 11 by omega))
  exact ⟨a - 11, key ▸ y7⟩

#print axioms sharp_recursion_11_7b

end RelaxedCollatz.Hole35Light
