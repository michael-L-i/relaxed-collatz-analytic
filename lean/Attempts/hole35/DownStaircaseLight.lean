import Attempts.hole35.BestApproxLight

/-!
# Track `hole35`, round 410 (ledger A934): the CERT21 mirror — staircase steps for DOWN half-gaps (every coefficient)

Paper: notes §1897–§1900.  CERT21 offsets are DOWN half-gaps `D(c; x, y)`: `2D + c·3^y = 2^x + 1` (A921, `c = K'`).
For an UPPER approximant `j/k` of `log₂ 3` (`3^k ≤ 2^j`) the coefficient cancels:
`D(c; x, y) − 3^k·D(c; x − j, y − k) = 2^(x−j−1)(2^j − 3^k) − B_k`, so a staircase `cOf e = 2^s (2^j − 3^k)` (length `k`)
gives digits `e_i + (x − j − 1 − s)` in front of `D(c; x − j, y − k)`:

* `down_staircase_step` : `D(c; x − j, y − k) ∈ A` with digits `≤ x − j − 1 − s` (`D' + 1 < 2^(x−j−s)`) ⟹
  `D(c; x, y) ∈ A` — for EVERY coefficient `c`.
* staircases `(2, 1)` (`e = [0]`, `s = 0`) and `(8, 5)` (`e = [4, 4, 2, 0, 0]`, `s = 4`, `208 = 16·13`).
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem down_staircase_step {c x y j k s D D' cA : Nat} {e : List Nat} (hp : e.Pairwise (· ≥ ·))
    (hlen : e.length = k) (hc : cOf e = 2 ^ s * (2 ^ j - 3 ^ k)) (hjk : 3 ^ k ≤ 2 ^ j)
    (hxj : j + s + 1 ≤ x) (hky : k ≤ y)
    (hD : 2 * D + c * 3 ^ y = 2 ^ x + 1) (hD' : 2 * D' + c * 3 ^ (y - k) = 2 ^ (x - j) + 1)
    (hsmall : D' + 1 < 2 ^ (x - j - s)) (hA : InA cA D') : ∃ c, InA c D := by
  obtain ⟨l, hpl, -, hml⟩ := hA
  set E := x - j - 1 - s with hE
  have hlD : ∀ z ∈ l, z ≤ E := by
    intro z hz
    have h1 := top_le l hpl z hz
    rw [hml] at h1
    by_contra hcon
    have : 2 ^ (x - j - s) ≤ 2 ^ z := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine ⟨E + cOf e, e.map (· + E) ++ l, ?_, ?_, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨hp.map _ (fun a b hab => by omega), hpl, ?_⟩
    intro a ha b hb
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp ha
    have := hlD b hb; omega
  · intro z hz
    rcases List.mem_append.mp hz with h | h
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
      have := le_cOf e w hw; omega
    · have := hlD z h; omega
  · rw [mOf_append, List.length_map, hlen, hml]
    have hmap := cOf_map_add E e
    have heq := cOf_eq (e.map (· + E))
    rw [List.length_map, hlen, hmap, hc] at heq
    have hB := two_Bq k
    have eT : 2 ^ E * 2 ^ s = 2 ^ (x - j - 1) := by rw [← Nat.pow_add]; congr 1; omega
    have e1 : 2 ^ x = 2 * (2 ^ j * 2 ^ (x - j - 1)) := by
      have h := (show 2 ^ ((j + (x - j - 1)) + 1) = 2 * (2 ^ j * 2 ^ (x - j - 1)) by
        rw [Nat.pow_succ, Nat.pow_add]; ring)
      rwa [show (j + (x - j - 1)) + 1 = x by omega] at h
    have e2 : 2 ^ (x - j) = 2 * 2 ^ (x - j - 1) := by
      have h := (show 2 ^ ((x - j - 1) + 1) = 2 * 2 ^ (x - j - 1) by rw [Nat.pow_succ]; ring)
      rwa [show (x - j - 1) + 1 = x - j by omega] at h
    have e3 : c * 3 ^ y = 3 ^ k * (c * 3 ^ (y - k)) := by
      rw [show y = k + (y - k) by omega, Nat.pow_add]; simp only [show k + (y - k) - k = y - k by omega]; ring
    rw [← mul_assoc, eT] at heq
    rw [e1, e3] at hD; rw [e2] at hD'
    have hsub : 2 ^ (x - j - 1) * (2 ^ j - 3 ^ k) + 2 ^ (x - j - 1) * 3 ^ k = 2 ^ (x - j - 1) * 2 ^ j := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hjk]
    have h1 : 3 ^ k * (2 * D' + c * 3 ^ (y - k)) = 3 ^ k * (2 * 2 ^ (x - j - 1) + 1) := by rw [hD']
    generalize mOf (e.map (· + E)) = X at heq ⊢
    generalize 2 ^ (x - j - 1) * (2 ^ j - 3 ^ k) = Y at heq hsub
    nlinarith [heq, hsub, h1, hD, hB]

/-- Upper staircase `(2, 1)`: `cOf [0] = 1 = 2^0 (2^2 − 3)`. -/
theorem dstair_2_1 : cOf [0] = 2 ^ 0 * (2 ^ 2 - 3 ^ 1) := by decide

/-- Upper staircase `(8, 5)`: `cOf [4, 4, 2, 0, 0] = 208 = 2^4 (2^8 − 3^5)`. -/
theorem dstair_8_5 : cOf [4, 4, 2, 0, 0] = 2 ^ 4 * (2 ^ 8 - 3 ^ 5) := by decide

/-- **Mirror obstruction**: a DOWN step `(j, k)` needs an admissible target `c·3^(y−k) ≤ 2^(x−j)`, which forces
`c·3^y·2^j ≤ 2^x·3^k`, i.e. `2^j/3^k ≤ ρ := 2^x/(c·3^y)`.  At a CERT21 cell `ρ < 1 + 3/(4K')`, so any DOWN step from a
cell needs an upper approximant with defect `2^j/3^k − 1 < 3/(4K')`. -/
theorem down_step_needs_better_approx {c x y j k : Nat} (hky : k ≤ y) (hjx : j ≤ x)
    (hadm : c * 3 ^ (y - k) ≤ 2 ^ (x - j)) : c * 3 ^ y * 2 ^ j ≤ 2 ^ x * 3 ^ k := by
  have e1 : 3 ^ y = 3 ^ (y - k) * 3 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  have e2 : 2 ^ x = 2 ^ (x - j) * 2 ^ j := by rw [← Nat.pow_add]; congr 1; omega
  rw [e1, e2]
  calc c * (3 ^ (y - k) * 3 ^ k) * 2 ^ j = (c * 3 ^ (y - k)) * 2 ^ j * 3 ^ k := by ring
    _ ≤ 2 ^ (x - j) * 2 ^ j * 3 ^ k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hadm)

#print axioms down_step_needs_better_approx
#print axioms down_staircase_step
#print axioms dstair_8_5

end RelaxedCollatz.Hole35Light
