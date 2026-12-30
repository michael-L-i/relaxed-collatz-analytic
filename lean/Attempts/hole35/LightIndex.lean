import Attempts.hole35.CoverLight

/-!
# Track `hole35`: index of the light development (round 35, A562)

Imports all six light files (`MersenneLight`, `CellLight`, `DescentLight`, `W2Light`, `GoodPairLight`, `CoverLight`)
(transitively, through `CoverLight`) and states:

* `coverage_of_hole_avoidance`  : if no W₂ offset `2^a mod 3^k − B_k` (`k ≥ 9`, `a ≤ 2k`, residue `≥ B_k`) is a hole
  of the stable set, then every positive integer is reached from 1 by `x ↦ 2x`, `x ↦ (x − 1)/3`.
* `counterexample_gives_hole`   : conversely, an unreachable positive integer forces such an offset to be outside `A_a`.
* `hole_in_every_block`         : every block `L ≥ 2` contains a non-trivial hole (in no `A_c`).
* round 37: `inA_of_le_two_pow`, `w2light_iff_not_hole` (cap-free form of W₂), `first_shell_mp'`, `first_shell_hole'`.

Check with `scripts/check_light.sh`.
-/

namespace RelaxedCollatz.Hole35Light

/-- **Summary: the relaxed conjecture follows from hole avoidance at the W₂ cells.** -/
theorem coverage_of_hole_avoidance
    (h : ∀ k a : ℕ, 9 ≤ k → a ≤ 2 * k → Bq k ≤ 2 ^ a % 3 ^ k → InA a (2 ^ a % 3 ^ k - Bq k)) :
    ∀ n : ℕ, 0 < n → Reach n :=
  relaxed_coverage_of_W2Light (w2light_iff_inA.mpr h)

/-- **Summary, contrapositive: a counterexample to the conjecture produces a hole at a W₂ cell.** -/
theorem counterexample_gives_hole {n : ℕ} (hn : 0 < n) (hno : ¬ Reach n) :
    ∃ k a : ℕ, 9 ≤ k ∧ a ≤ 2 * k ∧ Bq k ≤ 2 ^ a % 3 ^ k ∧ ¬ InA a (2 ^ a % 3 ^ k - Bq k) := by
  apply not_w2light_iff.mp
  intro hW
  exact hno (relaxed_coverage_of_W2Light hW n hn)

#print axioms coverage_of_hole_avoidance
#print axioms counterexample_gives_hole
#print axioms relaxed_coverage_of_W2Light
#print axioms w2light_iff_inA
#print axioms criterion
#print axioms centre_block
#print axioms shell_mp
#print axioms reach_identity
#print axioms memA_iff
#print axioms exists_good_pair_elem
#print axioms hole_family_seven

/-- **A non-trivial hole in every block** (round 36, A563): for every `L ≥ 2` there is `q` with `2^L ≤ q < 2^(L+2) − 1`,
`q ≢ 2 (mod 3)`, that is in no `A_c`.  (The centre hole `q = 2^L + B_v + 1` for the least `v` with `2^L + 2 ≤ 3^v`.)
In particular the stable set has infinitely many non-trivial holes. -/
theorem hole_in_every_block (L : ℕ) (hL : 2 ≤ L) :
    ∃ q, 2 ^ L ≤ q ∧ q + 1 < 2 ^ (L + 2) ∧ q % 3 ≠ 2 ∧ ∀ c, ¬ InA c q := by
  have h4 : 4 ≤ 2 ^ L := by
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hL
    simpa using this
  have hex : ∃ v, 2 ^ L + 2 ≤ 3 ^ v := by
    refine ⟨L + 2, ?_⟩
    have h1 : 2 ^ L ≤ 3 ^ L := Nat.pow_le_pow_left (by norm_num) L
    have e : 3 ^ (L + 2) = 9 * 3 ^ L := by rw [pow_add]; ring
    rw [e]; omega
  classical
  have hv := Nat.find_spec hex
  have hv0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hv
    omega
  obtain ⟨w, hw⟩ : ∃ w, Nat.find hex = w + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hmin : ¬ (2 ^ L + 2 ≤ 3 ^ w) := Nat.find_min hex (by omega)
  rw [hw] at hv
  have hBw := two_Bq w
  have hBv := two_Bq (w + 1)
  have e3 : 3 ^ (w + 1) = 3 * 3 ^ w := by rw [pow_succ]; ring
  have eB : Bq (w + 1) = 3 * Bq w + 1 := rfl
  have e4 : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [pow_add]; ring
  have hmod := two_pow_mod_three L
  have hcls : (2 ^ L + Bq (w + 1) + 1 + 1) % 3 = 2 ^ L % 3 := by rw [eB]; omega
  refine ⟨2 ^ L + Bq (w + 1) + 1, by omega, by rw [e4, eB]; omega, by rw [eB] at hcls ⊢; omega, ?_⟩
  exact centre_block (L := L) (v := w + 1) (r := 1) (by rw [e4, eB]; omega) hcls hv (le_refl 1)
    (by rw [Nat.mul_one]; omega)

#print axioms hole_in_every_block

/-! ## Round 37 (A564): two items from the audit of A563 -/

/-- The cap is not restrictive below `2^a`: a member `q` with `q + 1 ≤ 2^a` is in `A_a`. -/
theorem inA_of_le_two_pow {c q a : ℕ} (h : InA c q) (hq : q + 1 ≤ 2 ^ a) : InA a q := by
  obtain ⟨w, hw, _, rfl⟩ := h
  exact ⟨w, hw, fun x hx => le_of_two_pow_le (Nat.le_trans (top_le w hw x hx) hq), rfl⟩

/-- **W₂ as hole avoidance, cap-free**: `W2Light` holds iff every W₂ offset is in some `A_c`, i.e. is not a hole. -/
theorem w2light_iff_not_hole :
    W2Light ↔ ∀ k a : ℕ, 9 ≤ k → a ≤ 2 * k → Bq k ≤ 2 ^ a % 3 ^ k → ∃ c, InA c (2 ^ a % 3 ^ k - Bq k) := by
  rw [w2light_iff_inA]
  constructor
  · intro h k a hk ha hρ
    exact ⟨a, h k a hk ha hρ⟩
  · intro h k a hk ha hρ
    obtain ⟨c, hc⟩ := h k a hk ha hρ
    refine inA_of_le_two_pow hc ?_
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hB : Bq (k' + 1) = 3 * Bq k' + 1 := rfl
    have hle : 2 ^ a % 3 ^ (k' + 1) ≤ 2 ^ a := Nat.mod_le _ _
    omega

/-- **First-shell lemma without the hypothesis `9 ≤ 3^v`** (suggested by the audit): the levels `v ≤ 1` are finite checks. -/
theorem first_shell_mp' {L v r q c : ℕ} (hlt : q + 1 < 2 ^ (L + 2)) (hcls : (q + 1) % 3 = 2 ^ L % 3)
    (h2 : 2 ^ L + 2 ≤ 3 ^ (v + 1)) (hq : q + Bq v = 2 ^ L + 3 ^ v * r) (hA : InA c q) : InA 2 r := by
  by_cases hv : 9 ≤ 3 ^ v
  · exact first_shell_mp hlt hcls hv h2 hq hA
  · have hv1 : v ≤ 1 := by
      by_contra hcon
      have := Nat.pow_le_pow_right (by norm_num : 0 < 3) (show 2 ≤ v by omega)
      norm_num at this
      omega
    have hAL : InA L q := by
      obtain ⟨w, hw, _, rfl⟩ := hA
      exact ⟨w, hw, block_bound w hw L hlt hcls, rfl⟩
    have hL2 : L ≤ 2 := by
      by_contra hcon
      have h8 := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 3 ≤ L by omega)
      have h9 : 3 ^ (v + 1) ≤ 3 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at h8 h9
      omega
    have hvc : v = 0 ∨ v = 1 := by omega
    have hLc : L = 0 ∨ L = 1 ∨ L = 2 := by omega
    rcases hvc with rfl | rfl
    · -- v = 0: no q satisfies the hypotheses
      exfalso
      rcases hLc with rfl | rfl | rfl <;> norm_num [Bq] at hq hlt hcls h2 <;> omega
    · rcases hLc with rfl | rfl | rfl
      · norm_num [Bq] at hq hlt
        have hr : r = 0 ∨ r = 1 := by omega
        rcases hr with rfl | rfl <;> exact (memA_iff (f := 3) (by decide)).mp (by decide)
      · norm_num [Bq] at hq hlt
        have hr : r = 0 ∨ r = 1 := by omega
        rcases hr with rfl | rfl <;> exact (memA_iff (f := 3) (by decide)).mp (by decide)
      · norm_num [Bq] at hq hlt
        have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
        rcases hr with rfl | rfl | rfl | rfl
        · exact (memA_iff (f := 3) (by decide)).mp (by decide)
        · exact (memA_iff (f := 3) (by decide)).mp (by decide)
        · exfalso
          have hq9 : q = 9 := by omega
          subst hq9
          exact not_inA_of_memA (f := 9) (by decide) (by decide) hAL
        · exact (memA_iff (f := 3) (by decide)).mp (by decide)

/-- First-shell holes without `9 ≤ 3^v`. -/
theorem first_shell_hole' {L v r q : ℕ} (hlt : q + 1 < 2 ^ (L + 2)) (hcls : (q + 1) % 3 = 2 ^ L % 3)
    (h2 : 2 ^ L + 2 ≤ 3 ^ (v + 1)) (hq : q + Bq v = 2 ^ L + 3 ^ v * r) (hr : ¬ InA 2 r) : ∀ c, ¬ InA c q :=
  fun _ hA => hr (first_shell_mp' hlt hcls h2 hq hA)

#print axioms w2light_iff_not_hole
#print axioms first_shell_mp'

end RelaxedCollatz.Hole35Light
