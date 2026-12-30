import Attempts.hole35.HoleClassCoverageLight
import Attempts.hole35.Cov8Light

/-!
# Track `hole35`, round 130 (A657): ONE reachable cell per `N ≡ 5 (mod 8)`, in stable-set form, implies the relaxed conjecture

`C5A`: every `N ≡ 5 (mod 8)` has SOME class-five cell (level `m + 3`, exponent `h`, `2·D1 + 17·3^m + 27·3^m·N = 2^h`) whose
`D1` lies in the window `(2, 3.5)·3^m`, is divisible by 4, and has `D1/4 − B_m` in the stable set `A` (Young-diagram sums of
`2^j 3^i`; `∃ c, InA c q`).  This needs one cell per `N` and only a level-free membership test.

* `steps_of_cell`        : the class-five fork applied to given cell data (either branch of the translation box gives a walk).
* `reach_of_C5A`         : `C5A → ∀ N, N % 8 = 5 → Reach N`   (via `inFL_top_iff'`, all exponents + 2, the fork).
* `relaxedCoverage_of_C5A` : `C5A → ∀ n > 0, Reach n`  (with `reach_all_of_class_five`).
`C5A` is OPEN (an Erdős-ternary-type statement: a power of 2 minus a multiple of 3^m must be a Young-diagram sum).
-/

namespace RelaxedCollatz.Hole35Light

/-- The fork step for given class-five cell data. -/
theorem steps_of_cell (N m h D1 : ℕ) (hN : N % 8 = 5) (hhi : 2 * D1 < 7 * 3 ^ m)
    (heq : 2 * D1 + 17 * 3 ^ m + 27 * 3 ^ m * N = 2 ^ h) (hbox : InFL m D1 ∨ InFL m (D1 + 2 * 3 ^ m)) :
    Steps N 1 (m + 3) h := by
  set P := 3 ^ m with hPdef
  have hPpos : 0 < P := by positivity
  have e3 : 3 ^ (m + 3) = 27 * P := by rw [pow_add]; norm_num; ring
  set D := 2 * D1 + 17 * P with hD
  have hDeq : D + 27 * P * N = 2 ^ h := by omega
  have hh3 : 3 ≤ h := by
    by_contra hc
    push Not at hc
    have : 2 ^ h ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 17 ≤ 17 * P := by nlinarith
    omega
  have hsize : D + 2 < 3 ^ (m + 3) := by rw [e3]; omega
  have heq' : D + 3 ^ (m + 3) * N = 2 ^ h := by rw [e3]; linarith [hDeq]
  have hD1eq : D = 2 * D1 + 17 * P := rfl
  have hD_in : InFL (m + 3) D := by
    rw [class_five_fork_iff hsize hh3 hN heq']
    rcases hbox with ⟨u, hlen, hp, hc⟩ | ⟨u, hlen, hp, hc⟩
    · right
      refine ⟨u.map (· + 1), by simp [hlen], List.Pairwise.map _ (fun x y hxy => by omega) hp,
        fun x hx => ?_, ?_⟩
      · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; omega
      · rw [cOf_map_add, hc, hD1eq]; ring
    · left
      refine ⟨cOf (u.map (· + 1)), ⟨u.map (· + 1), by simp [hlen],
        List.Pairwise.map _ (fun x y hxy => by omega) hp, rfl⟩, ?_⟩
      rw [cOf_map_add, hc, hD1eq]; ring
  obtain ⟨l, hlen, hp, hc⟩ := hD_in
  refine (reach_identity N 1 (m + 3) h).mpr ⟨l, hlen, hp, fun x hx => ?_, ?_⟩
  · have h1 := two_pow_le_cOf l x hx
    have hPN : 0 < 27 * P * N := Nat.mul_pos (by omega) (by omega)
    have h2 : 2 ^ x < 2 ^ h := by rw [hc] at h1; omega
    exact le_of_lt ((Nat.pow_lt_pow_iff_right (by norm_num)).mp h2)
  · rw [hc]; linarith [heq']

/-- **C5A**: one class-five cell per `N` whose `D1/4 − B_m` is a Young-diagram sum. -/
def C5A : Prop :=
  ∀ N : ℕ, N % 8 = 5 → ∃ m h D1 c : ℕ, 2 * 3 ^ m < D1 ∧ 2 * D1 < 7 * 3 ^ m ∧ D1 % 4 = 0 ∧
    2 * D1 + 17 * 3 ^ m + 27 * 3 ^ m * N = 2 ^ h ∧ InA c (D1 / 4 - Bq m)

theorem reach_of_C5A (hC : C5A) (N : ℕ) (hN : N % 8 = 5) : Reach N := by
  obtain ⟨m, h, D1, c, hlo, hhi, h4, heq, hA⟩ := hC N hN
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

/-- **The relaxed conjecture from one stable-set cell per `N ≡ 5 (mod 8)`.** -/
theorem relaxedCoverage_of_C5A (hC : C5A) : ∀ n : ℕ, 0 < n → Reach n :=
  reach_all_of_class_five (fun N hN => reach_of_C5A hC N hN)

#print axioms steps_of_cell
#print axioms reach_of_C5A
#print axioms relaxedCoverage_of_C5A

end RelaxedCollatz.Hole35Light
