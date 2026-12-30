import Attempts.hole35.FrozenProgression

/-! C-R71. Exact comparisons used before summing discrepancies.
    All statements use an arbitrary fixed target. -/

namespace RelaxedCollatz.Hole35Light

theorem transfer_three_four {m w : ℕ} (hm : m % 3 ≠ 0)
    (path : Fwd (3 * w) m) : Fwd (4 * w) m := by
  suffices ∀ {x y : ℕ}, Fwd x y → y % 3 ≠ 0 →
      ∀ v, x = 3 * v → Fwd (4 * v) y from this path hm w rfl
  intro x y walk
  induction walk with
  | refl x => intro hy v hv; omega
  | @triple x y rest _ =>
    intro hy v hv
    apply Fwd.triple
    apply Fwd.triple
    apply Fwd.half (by omega)
    apply Fwd.half (by omega)
    convert rest using 1; omega
  | @half x y he rest ih =>
    intro hy v hv
    apply Fwd.half (by omega)
    have h := ih hy (v / 2) (by omega)
    convert h using 1; omega

private theorem ordinary_block (t : ℕ) : step^[3] (4 * t + 1) = 3 * t + 1 := by
  have h1 : step (4 * t + 1) = 12 * t + 4 := by unfold step; split <;> omega
  have h2 : step (12 * t + 4) = 6 * t + 2 := by unfold step; split <;> omega
  have h3 : step (6 * t + 2) = 3 * t + 1 := by unfold step; split <;> omega
  change step (step (step (4 * t + 1))) = _
  rw [h1, h2, h3]

theorem ordinary_four_blocks (s : ℕ) :
    step^[12] (768 * s + 1) = 243 * s + 1 := by
  have h1 : step^[3] (768 * s + 1) = 576 * s + 1 := by
    rw [show 768 * s + 1 = 4 * (192 * s) + 1 by ring, ordinary_block]
    ring
  have h2 : step^[3] (576 * s + 1) = 432 * s + 1 := by
    rw [show 576 * s + 1 = 4 * (144 * s) + 1 by ring, ordinary_block]
    ring
  have h3 : step^[3] (432 * s + 1) = 324 * s + 1 := by
    rw [show 432 * s + 1 = 4 * (108 * s) + 1 by ring, ordinary_block]
    ring
  have h4 : step^[3] (324 * s + 1) = 243 * s + 1 := by
    rw [show 324 * s + 1 = 4 * (81 * s) + 1 by ring, ordinary_block]
    ring
  rw [show 12 = 3 + (3 + (3 + 3)) by rfl, Function.iterate_add_apply,
    Function.iterate_add_apply, Function.iterate_add_apply]
  rw [h1, h2, h3, h4]

theorem long_return : Steps 1 1 4 7 := by
  apply Steps.triple
  apply Steps.triple
  apply Steps.triple
  apply Steps.half (by decide)
  apply Steps.half (by decide)
  apply Steps.half (by decide)
  apply Steps.triple
  apply Steps.half (by decide)
  apply Steps.half (by decide)
  apply Steps.half (by decide)
  apply Steps.half (by decide)
  exact .refl _

theorem relaxed_meeting (s : ℕ) : Fwd (128 * s) (243 * s + 1) := by
  apply Fwd.triple
  have p := clock_fwd (translate_steps long_return (3 * s))
  convert p using 1 <;> norm_num <;> ring

theorem switch_at_128 {m s : ℕ} (hne : 256 * s ≠ m)
    (good : Fwd (256 * s) m) (bad : ¬ Fwd (128 * s) m) :
    ∃ i < 12, Fwd (step^[i] (768 * s + 1)) m ∧
      ¬ Fwd (step^[i + 1] (768 * s + 1)) m := by
  have first : Fwd (768 * s + 1) m := by
    cases good with
    | refl => exact False.elim (hne rfl)
    | triple h => convert h using 1; ring
    | half _ h =>
      have e : 256 * s / 2 = 128 * s := by omega
      rw [e] at h
      exact False.elim (bad h)
  by_contra! h
  have all : ∀ i ≤ 12, Fwd (step^[i] (768 * s + 1)) m := by
    intro i
    induction i with
    | zero => intro _; exact first
    | succ i ih => intro hi; exact h i (by omega) (ih (by omega))
  have last := all 12 le_rfl
  rw [ordinary_four_blocks] at last
  exact bad ((relaxed_meeting s).trans last)

#print axioms transfer_three_four
#print axioms ordinary_four_blocks
#print axioms relaxed_meeting
#print axioms switch_at_128
end RelaxedCollatz.Hole35Light
