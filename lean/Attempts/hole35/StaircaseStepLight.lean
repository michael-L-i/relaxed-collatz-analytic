import Attempts.hole35.SharpRecursion117Light

/-!
# Track `hole35`, round 406 (ledger A930): the general staircase step for SHARP-HIT, and the gap-closing step (38, 24)

Paper: notes §1881–§1884.  For a lower approximant `j/k` of `log₂ 3` (`2^j ≤ 3^k`) and a nonincreasing list `e` of
length `k` with `cOf e = 2^s (3^k − 2^j)` (a "staircase"), the digits `e_i + D` (`D = a − j − s`) followed by any
representation of `M' = M(a − j, v − k)` with digits `≤ D` represent `M = M(a, v)`:

* `staircase_step` : `MR(a, v) ⟸ MR(a − j, v − k)` whenever `M' + 1 < 2^(D+1)` (cap via `top_le`).
  `(3, 2)` (A928) and `(11, 7)` (A929) are the staircases `[0,0]`, `[3,1,1,0,0,0,0]`.
* instances `step_19_12` (`s = 6`) and `step_38_24` (`s = 5`): the latter covers `r' ∈ [2.0549, 2.1834)` and closes the
  window gap `[2.0906, 2.1357)` left by `(11, 7)` and `(19, 12)` (A929 addendum).
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem le_cOf : ∀ (e : List Nat), ∀ x ∈ e, x ≤ cOf e := by
  intro e
  induction e with
  | nil => intro x hx; simp at hx
  | cons h t ih =>
    intro x hx
    have hh : h < 2 ^ h := Nat.lt_two_pow_self
    rcases List.mem_cons.mp hx with rfl | hx'
    · simp only [cOf]; omega
    · have := ih x hx'; simp only [cOf]; omega

theorem staircase_step {a v j k s M M' c : Nat} {e : List Nat} (hp : e.Pairwise (· ≥ ·)) (hlen : e.length = k)
    (hc : cOf e = 2 ^ s * (3 ^ k - 2 ^ j)) (hjk : 2 ^ j ≤ 3 ^ k) (haj : j + s ≤ a) (hvk : k ≤ v)
    (hM : 2 * M + 2 ^ (a + 1) = 3 ^ v + 1) (hM' : 2 * M' + 2 ^ (a - j + 1) = 3 ^ (v - k) + 1)
    (hsmall : M' + 1 < 2 ^ (a - j - s + 1)) (hA : InA c M') : ∃ c, InA c M := by
  obtain ⟨l, hpl, -, hml⟩ := hA
  have hlD : ∀ y ∈ l, y ≤ a - j - s := by
    intro y hy
    have h1 := top_le l hpl y hy
    rw [hml] at h1
    by_contra hcon
    have : 2 ^ (a - j - s + 1) ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  set D := a - j - s with hD
  refine ⟨D + cOf e, e.map (· + D) ++ l, ?_, ?_, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨hp.map _ (fun x y hxy => by omega), hpl, ?_⟩
    intro x hx y hy
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp hx
    have := hlD y hy; omega
  · intro y hy
    rcases List.mem_append.mp hy with h | h
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
      have := le_cOf e z hz; omega
    · have := hlD y h; omega
  · rw [mOf_append, List.length_map, hlen, hml]
    have hmap := cOf_map_add D e
    have heq := cOf_eq (e.map (· + D))
    rw [List.length_map, hlen, hmap, hc] at heq
    have hB := two_Bq k
    have eT : 2 ^ D * 2 ^ s = 2 ^ (a - j) := by rw [← Nat.pow_add]; congr 1; omega
    have e1 : 2 ^ (a + 1) = 2 * (2 ^ j * 2 ^ (a - j)) := by
      rw [show a + 1 = (j + (a - j)) + 1 by omega, Nat.pow_succ, Nat.pow_add]; ring
    have e2 : 2 ^ (a - j + 1) = 2 * 2 ^ (a - j) := by rw [Nat.pow_succ]; ring
    have e3 : 3 ^ v = 3 ^ k * 3 ^ (v - k) := by rw [← Nat.pow_add]; congr 1; omega
    rw [← mul_assoc, eT] at heq
    rw [e1, e3] at hM; rw [e2] at hM'
    have hsub : 2 ^ (a - j) * (3 ^ k - 2 ^ j) + 2 ^ (a - j) * 2 ^ j = 2 ^ (a - j) * 3 ^ k := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hjk]
    have h1 : 3 ^ k * (2 * M' + 2 * 2 ^ (a - j)) = 3 ^ k * (3 ^ (v - k) + 1) := by rw [hM']
    generalize mOf (e.map (· + D)) = X at heq ⊢
    generalize 2 ^ (a - j) * (3 ^ k - 2 ^ j) = Y at heq hsub
    nlinarith [heq, hsub, h1, hM, hB]

/-- The `(19, 12)` staircase (`s = 6`). -/
theorem stair_19_12 : cOf [14, 12, 12, 9, 8, 3, 3, 2, 2, 2, 0, 0] = 2 ^ 6 * (3 ^ 12 - 2 ^ 19) := by decide

/-- The `(38, 24)` staircase (`s = 5`). -/
theorem stair_38_24 :
    cOf [24, 19, 19, 19, 18, 17, 17, 15, 14, 13, 13, 11, 10, 9, 9, 8, 7, 7, 4, 3, 3, 2, 0, 0]
      = 2 ^ 5 * (3 ^ 24 - 2 ^ 38) := by decide

theorem step_38_24 {a v M M' c : Nat} (ha : 43 ≤ a) (hv : 24 ≤ v)
    (hM : 2 * M + 2 ^ (a + 1) = 3 ^ v + 1) (hM' : 2 * M' + 2 ^ (a - 38 + 1) = 3 ^ (v - 24) + 1)
    (hsmall : M' + 1 < 2 ^ (a - 38 - 5 + 1)) (hA : InA c M') : ∃ c, InA c M :=
  staircase_step (e := [24, 19, 19, 19, 18, 17, 17, 15, 14, 13, 13, 11, 10, 9, 9, 8, 7, 7, 4, 3, 3, 2, 0, 0])
    (by decide) rfl stair_38_24 (by decide) (by omega) hv hM hM' hsmall hA

theorem step_19_12 {a v M M' c : Nat} (ha : 25 ≤ a) (hv : 12 ≤ v)
    (hM : 2 * M + 2 ^ (a + 1) = 3 ^ v + 1) (hM' : 2 * M' + 2 ^ (a - 19 + 1) = 3 ^ (v - 12) + 1)
    (hsmall : M' + 1 < 2 ^ (a - 19 - 6 + 1)) (hA : InA c M') : ∃ c, InA c M :=
  staircase_step (e := [14, 12, 12, 9, 8, 3, 3, 2, 2, 2, 0, 0]) (by decide) rfl stair_19_12 (by decide) (by omega)
    hv hM hM' hsmall hA

#print axioms staircase_step
#print axioms step_19_12
#print axioms step_38_24

end RelaxedCollatz.Hole35Light

namespace RelaxedCollatz.Hole35Light
/-- The `(57, 36)` staircase (`s = 4`). -/
theorem stair_57_36 :
    cOf [36,33,28,28,28,28,27,25,25,25,23,23,23,20,19,19,19,18,17,15,15,13,12,12,12,10,10,8,6,4,3,2,1,1,0,0]
      = 2 ^ 4 * (3 ^ 36 - 2 ^ 57) := by decide
/-- The `(76, 48)` staircase (`s = 4`). -/
theorem stair_76_48 :
    cOf [43,42,41,41,39,38,37,37,36,36,35,33,32,32,31,28,27,26,26,25,23,22,22,21,21,21,19,18,17,17,15,14,14,12,12,10,9,8,8,8,8,5,5,3,3,2,0,0]
      = 2 ^ 4 * (3 ^ 48 - 2 ^ 76) := by decide
/-- The `(84, 53)` staircase (`s = 8`). -/
theorem stair_84_53 :
    cOf [45,43,43,41,41,40,38,36,35,35,35,35,34,34,34,31,31,30,30,29,27,27,25,25,24,24,21,20,19,17,16,16,16,16,16,16,14,13,12,10,10,10,10,6,5,4,3,2,2,0,0,0,0]
      = 2 ^ 8 * (3 ^ 53 - 2 ^ 84) := by decide
/-- The `(103, 65)` staircase (`s = 6`). -/
theorem stair_103_65 :
    cOf [68,68,65,62,62,62,62,61,61,61,58,58,58,57,55,54,53,53,53,46,44,43,42,41,39,38,35,34,31,30,29,28,27,26,25,24,23,22,21,21,20,18,17,17,17,16,16,16,16,13,11,10,9,8,8,6,6,5,5,5,5,4,2,0,0]
      = 2 ^ 6 * (3 ^ 65 - 2 ^ 103) := by decide
#print axioms stair_57_36
#print axioms stair_84_53
#print axioms stair_103_65

end RelaxedCollatz.Hole35Light
