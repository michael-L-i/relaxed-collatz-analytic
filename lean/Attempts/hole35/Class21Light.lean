import Attempts.hole35.C5ACertLight

/-!
# Track `hole35`, round 306 (ledger A830): the mod-32 class reduction in the light development, and coverage from CERT₂₁

Paper: notes §1512–1513 (one class suffices; §838 step 4 used the library `relaxedCoverage_of_class23`, which needs
`import Mathlib`, over the memory limit).

* `iter_third`        : `f x = 3x + 1`, `f^[i] N = 3^i N + B_i`, and `Reach (f^[i] N) → Reach N` for `N > 0`.
* `reach_class5_of_class21` : `(∀ N ≡ 21 mod 32, Reach N) → ∀ N ≡ 5 mod 8, Reach N`
                       (orbits of `x ↦ 3x+1`: `N ≡ 5, 13, 29 (mod 32)` reach class 21 after 8, 12, 4 steps).
* `relaxedCoverage_of_class21` : class 21 mod 32 suffices for the relaxed conjecture.
* `CERT21`, `relaxedCoverage_of_CERT21` : **if every `N ≡ 21 (mod 32)` has a class-five cell whose `D1/4 − B_m` carries a
  lower-band certificate, then every positive integer is reachable.**
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem iter_formula (i N : ℕ) : (fun x => 3 * x + 1)^[i] N = 3 ^ i * N + Bq i := by
  induction i generalizing N with
  | zero => simp [Bq]
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih]
    have h2 := two_Bq i
    simp only [Bq, pow_succ]
    nlinarith [h2]

theorem iter_third (i : ℕ) : ∀ N : ℕ, 0 < N → Reach ((fun x => 3 * x + 1)^[i] N) → Reach N := by
  induction i with
  | zero => intro N _ h; simpa using h
  | succ i ih =>
    intro N hN h
    rw [Function.iterate_succ_apply] at h
    exact Reach.third hN (ih (3 * N + 1) (by omega) h)

theorem reach_class5_of_class21 (h21 : ∀ N : ℕ, N % 32 = 21 → Reach N) : ∀ N : ℕ, N % 8 = 5 → Reach N := by
  intro N hN
  have hpos : 0 < N := by omega
  have hB4 : Bq 4 = 40 := by decide
  have hB8 : Bq 8 = 3280 := by decide
  have hB12 : Bq 12 = 265720 := by decide
  rcases (by omega : N % 32 = 5 ∨ N % 32 = 13 ∨ N % 32 = 21 ∨ N % 32 = 29) with h | h | h | h
  · apply iter_third 8 N hpos
    apply h21
    rw [iter_formula, hB8]; norm_num; omega
  · apply iter_third 12 N hpos
    apply h21
    rw [iter_formula, hB12]; norm_num; omega
  · exact h21 N h
  · apply iter_third 4 N hpos
    apply h21
    rw [iter_formula, hB4]; norm_num; omega

theorem relaxedCoverage_of_class21 (h21 : ∀ N : ℕ, N % 32 = 21 → Reach N) : ∀ n : ℕ, 0 < n → Reach n :=
  reach_all_of_class_five (reach_class5_of_class21 h21)

/-- **CERT₂₁**: every `N ≡ 21 (mod 32)` has a class-five cell whose `D1/4 − B_m` has a lower-band certificate. -/
def CERT21 : Prop :=
  ∀ N : ℕ, N % 32 = 21 → ∃ m h D1 : ℕ, 2 * 3 ^ m < D1 ∧ 2 * D1 < 7 * 3 ^ m ∧ D1 % 4 = 0 ∧
    2 * D1 + 17 * 3 ^ m + 27 * 3 ^ m * N = 2 ^ h ∧ LB (D1 / 4 - Bq m)

/-- **The relaxed conjecture from CERT₂₁.** -/
theorem relaxedCoverage_of_CERT21 (hC : CERT21) : ∀ n : ℕ, 0 < n → Reach n := by
  apply relaxedCoverage_of_class21
  intro N hN
  obtain ⟨m, h, D1, hlo, hhi, h4, heq, hLB⟩ := hC N hN
  exact reach_of_LB_cell (by omega) hlo hhi h4 heq hLB

#print axioms iter_third
#print axioms reach_class5_of_class21
#print axioms relaxedCoverage_of_class21
#print axioms relaxedCoverage_of_CERT21

end RelaxedCollatz.Hole35Light
