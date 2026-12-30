import Attempts.hole35.C5ALight
import Attempts.hole35.ColumnLight

/-!
# Track `hole35`, round 299 (ledger A823): per-N C5A and lower-band certificates for cells

Paper: notes §841 (per-N refactor of `reach_of_C5A`, flagged "one-line refactor, not yet in Lean"), §1482.

* `C5A_at N`          : one class-five cell for this `N` with `D1/4 − B_m ∈ A`.
* `reach_of_C5A_at`   : `C5A_at N → Reach N` (per-N version of `reach_of_C5A`).
* `reach_of_LB_cell`  : a class-five cell of `N` whose `D1/4 − B_m` has a lower-band certificate `LB` gives `Reach N`.
  So a short arithmetic certificate (no staircase search) for ONE cell proves `Reach N` in Lean.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

/-- One class-five cell for this `N` with `D1/4 − B_m` a Young-diagram sum. -/
def C5A_at (N : ℕ) : Prop :=
  ∃ m h D1 c : ℕ, 2 * 3 ^ m < D1 ∧ 2 * D1 < 7 * 3 ^ m ∧ D1 % 4 = 0 ∧
    2 * D1 + 17 * 3 ^ m + 27 * 3 ^ m * N = 2 ^ h ∧ InA c (D1 / 4 - Bq m)

theorem reach_of_C5A_at {N : ℕ} (hN : N % 8 = 5) (hC : C5A_at N) : Reach N := by
  obtain ⟨m, h, D1, c, hlo, hhi, h4, heq, hA⟩ := hC
  have hB := two_Bq m
  have hB1 := two_Bq (m + 1)
  have e1 : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ]; ring
  have hge : Bq m ≤ D1 / 4 := by omega
  have hq : D1 / 4 - Bq m < Bq (m + 1) := by omega
  have hmem : InFL m (Bq m + (D1 / 4 - Bq m)) := (inFL_top_iff' hq).mpr ⟨c, hA⟩
  rw [show Bq m + (D1 / 4 - Bq m) = D1 / 4 by omega] at hmem
  obtain ⟨l, hlen, hp, hc⟩ := hmem
  have hD1 : InFL m D1 := ⟨l.map (· + 2), by simp [hlen], List.Pairwise.map _ (fun x y hxy => by omega) hp,
    by rw [cOf_map_add, hc]; omega⟩
  exact reach_of_steps (steps_of_cell N m h D1 hN hhi heq (Or.inl hD1)) (by omega) Reach.one

/-- **Certified cell ⟹ Reach N.** -/
theorem reach_of_LB_cell {N m h D1 : ℕ} (hN : N % 8 = 5) (hlo : 2 * 3 ^ m < D1) (hhi : 2 * D1 < 7 * 3 ^ m)
    (h4 : D1 % 4 = 0) (heq : 2 * D1 + 17 * 3 ^ m + 27 * 3 ^ m * N = 2 ^ h) (hLB : LB (D1 / 4 - Bq m)) :
    Reach N := by
  obtain ⟨c, hc⟩ := LB_member hLB
  exact reach_of_C5A_at hN ⟨m, h, D1, c, hlo, hhi, h4, heq, hc⟩

/-- **Demonstration (notes §1483):** `Reach 5` from ONE class-five cell (`m = 20`, `h = 39`, `D1 = 9882292468`) whose
`D1/4 − B_20 = 727180917` carries a 14-step lower-band certificate (found in `tmp/fable_attack/opus_r301_certcells.txt`; every step checked here by `decide`). -/
example : Reach 5 := by
  have hLB : LB (9882292468 / 4 - Bq 20) := by
    refine LB.step (h := (9882292468 / 4 - Bq 20)) (t := 73025092) (k := 19) (by decide) (Or.inl (by decide)) ?_
    refine LB.step (h := 73025092) (t := 25750866) (k := 16) (by decide) (Or.inl (by decide)) ?_
    refine LB.step (h := 25750866) (t := 2113753) (k := 16) (by decide) (Or.inl (by decide)) ?_
    refine LB.step (h := 2113753) (t := 658296) (k := 13) (by decide) (Or.inl (by decide)) ?_
    refine LB.step (h := 658296) (t := 196288) (k := 12) (by decide) (Or.inl (by decide)) ?_
    refine LB.step (h := 196288) (t := 83382) (k := 10) (by decide) (Or.inl (by decide)) ?_
    refine LB.step (h := 83382) (t := 26929) (k := 10) (by decide) (Or.inl (by decide)) ?_
    refine LB.step (h := 26929) (t := 8544) (k := 9) (by decide) (Or.inl (by decide)) ?_
    refine LB.step (h := 8544) (t := 2632) (k := 8) (by decide) (Or.inl (by decide)) ?_
    refine LB.step (h := 2632) (t := 1134) (k := 6) (by decide) (Or.inr ⟨by decide, by decide⟩) ?_
    refine LB.step (h := 1134) (t := 385) (k := 6) (by decide) (Or.inl (by decide)) ?_
    refine LB.step (h := 385) (t := 132) (k := 5) (by decide) (Or.inl (by decide)) ?_
    refine LB.step (h := 132) (t := 46) (k := 4) (by decide) (Or.inl (by decide)) ?_
    refine LB.step (h := 46) (t := 3) (k := 4) (by decide) (Or.inl (by decide)) ?_
    exact LB.small (by decide) (by decide)
  exact reach_of_LB_cell (N := 5) (m := 20) (h := 39) (D1 := 9882292468) (by decide) (by decide) (by decide) (by decide)
    (by decide) hLB

#print axioms reach_of_C5A_at
#print axioms reach_of_LB_cell

end RelaxedCollatz.Hole35Light
