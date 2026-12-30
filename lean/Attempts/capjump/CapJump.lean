import RelaxedCollatz
import Attempts.zeroset.ClassWin

/-!
# Track `capjump`: staircases with capped jumps, and with bounded height

`InFJ J a D` : `D` is the value of an `a`-term staircase all of whose jumps of the 2-exponent
(including the first exponent `v_0` and the last jump) are at most `J`.  Recursion of a finite
iterated function system with `J + 1` maps per level: `F^J_(a+1) = {2^j (z + 3^a) : z ∈ F^J_a, j ≤ J}`.

`InFH μ a D` : the same with every partial (Horner) state bounded by `μ·3^level` (track win3's "height").

All statements are for all levels.  Nothing here proves a window statement.
* `InFJ.inF`, `InFJ.mono`, `inFJ_succ_iff`, `inFJ_succ_odd`, `inFJ_succ_even` (top-down automaton).
* `InFH.inFJ` : height `μ` forces jumps `≤ J` when `3μ < 2^(J+1)` (height 16 ⟹ jumps ≤ 5; height 64 ⟹ ≤ 7).
* `InFJ.le` : jumps `≤ J` only give height `2^(J a)` at level `a` (no converse bound independent of `a`).
* `coverage_of_capWin`, `coverage_of_heightWin` : the capped / bounded-height class-window statements
  imply the conjecture (they are STRONGER than `WinCover3 3`).
-/

namespace RelaxedCollatz.CapJump

open RelaxedCollatz RelaxedCollatz.Dbns RelaxedCollatz.ZeroSet

/-- Staircase values with all jumps at most `J`. -/
inductive InFJ (J : ℕ) : ℕ → ℕ → Prop
  | zero : InFJ J 0 0
  | step {a z j : ℕ} : InFJ J a z → j ≤ J → InFJ J (a + 1) (2 ^ j * (z + 3 ^ a))

/-- Staircase values with all partial states at most `μ·3^level`. -/
inductive InFH (μ : ℕ) : ℕ → ℕ → Prop
  | zero : InFH μ 0 0
  | step {a z j : ℕ} : InFH μ a z → 2 ^ j * (z + 3 ^ a) ≤ μ * 3 ^ (a + 1) →
      InFH μ (a + 1) (2 ^ j * (z + 3 ^ a))

theorem InFJ.inF {J a D : ℕ} (h : InFJ J a D) : InF a D := by
  induction h with
  | zero => exact (inF_zero_iff 0).mpr rfl
  | step _ _ ih => exact (inF_succ_iff _ _).mpr ⟨_, _, ih, rfl⟩

theorem InFJ.mono {J J' a D : ℕ} (hJ : J ≤ J') (h : InFJ J a D) : InFJ J' a D := by
  induction h with
  | zero => exact InFJ.zero
  | step _ hj ih => exact InFJ.step ih (hj.trans hJ)

theorem inFJ_zero_iff (J D : ℕ) : InFJ J 0 D ↔ D = 0 := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact InFJ.zero

/-- The finite iterated function system: `J + 1` maps per level. -/
theorem inFJ_succ_iff (J a D : ℕ) :
    InFJ J (a + 1) D ↔ ∃ j z, j ≤ J ∧ InFJ J a z ∧ D = 2 ^ j * (z + 3 ^ a) := by
  constructor
  · intro h
    cases h with
    | step hz hj => exact ⟨_, _, hj, hz, rfl⟩
  · rintro ⟨j, z, hj, hz, rfl⟩
    exact InFJ.step hz hj

/-- Top-down, odd target: one forced child. -/
theorem inFJ_succ_odd {J a D : ℕ} (hodd : D % 2 = 1) :
    InFJ J (a + 1) D ↔ 3 ^ a ≤ D ∧ InFJ J a (D - 3 ^ a) := by
  rw [inFJ_succ_iff]
  constructor
  · rintro ⟨j, z, -, hz, rfl⟩
    have hj : j = 0 := by
      by_contra hj
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have : 2 ^ (j' + 1) * (z + 3 ^ a) = 2 * (2 ^ j' * (z + 3 ^ a)) := by rw [pow_succ]; ring
      rw [this] at hodd
      omega
    subst hj
    simp only [pow_zero, one_mul]
    exact ⟨by omega, by simpa using hz⟩
  · rintro ⟨hle, h⟩
    exact ⟨0, D - 3 ^ a, Nat.zero_le _, h, by simp; omega⟩

/-- Top-down, general target: the children are `D/2^j - 3^a` for `j ≤ J`, `2^j ∣ D`. -/
theorem inFJ_succ_children {J a D : ℕ} :
    InFJ J (a + 1) D ↔ ∃ j, j ≤ J ∧ 2 ^ j ∣ D ∧ 3 ^ a ≤ D / 2 ^ j ∧ InFJ J a (D / 2 ^ j - 3 ^ a) := by
  rw [inFJ_succ_iff]
  constructor
  · rintro ⟨j, z, hj, hz, rfl⟩
    have hp : 0 < 2 ^ j := by positivity
    refine ⟨j, hj, Dvd.intro _ rfl, ?_, ?_⟩
    · rw [Nat.mul_div_cancel_left _ hp]; omega
    · rw [Nat.mul_div_cancel_left _ hp]; simpa using hz
  · rintro ⟨j, hj, hdvd, hle, h⟩
    refine ⟨j, D / 2 ^ j - 3 ^ a, hj, h, ?_⟩
    rw [Nat.sub_add_cancel hle, Nat.mul_div_cancel' hdvd]

/-- Bounded height forces bounded jumps. -/
theorem InFH.inFJ {μ J a D : ℕ} (hμ : 3 * μ < 2 ^ (J + 1)) (h : InFH μ a D) : InFJ J a D := by
  induction h with
  | zero => exact InFJ.zero
  | @step a z j _ hb ih =>
    refine InFJ.step ih ?_
    by_contra hj
    have hJ : J + 1 ≤ j := by omega
    have h1 : 2 ^ (J + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hJ
    have h3 : 0 < 3 ^ a := by positivity
    have h2 : 2 ^ j * 3 ^ a ≤ μ * 3 ^ (a + 1) :=
      le_trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) hb
    have h4 : 2 ^ j * 3 ^ a ≤ (3 * μ) * 3 ^ a := by rw [pow_succ] at h2; linarith
    have h5 : 2 ^ j ≤ 3 * μ := Nat.le_of_mul_le_mul_right h4 h3
    omega

theorem InFH.inF {μ a D : ℕ} (h : InFH μ a D) : InF a D := by
  induction h with
  | zero => exact (inF_zero_iff 0).mpr rfl
  | step _ _ ih => exact (inF_succ_iff _ _).mpr ⟨_, _, ih, rfl⟩

/-- Capped jumps only bound the height by `2^(J a)` at level `a`. -/
theorem InFJ.le {J a D : ℕ} (h : InFJ J a D) : D ≤ 2 ^ (J * a) * 3 ^ a := by
  induction h with
  | zero => simp
  | @step a z j _ hj ih =>
    have h1 : 2 ^ j ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) hj
    have h2 : 1 ≤ 2 ^ (J * a) := Nat.one_le_two_pow
    have h3 : 0 < 3 ^ a := by positivity
    calc 2 ^ j * (z + 3 ^ a) ≤ 2 ^ J * (z + 3 ^ a) := Nat.mul_le_mul_right _ h1
      _ ≤ 2 ^ J * (2 ^ (J * a) * 3 ^ a + 2 ^ (J * a) * 3 ^ a) := by
          refine Nat.mul_le_mul_left _ (Nat.add_le_add ih ?_)
          exact Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ 2 ^ (J * (a + 1)) * 3 ^ (a + 1) := by
          have : 2 ^ (J * (a + 1)) = 2 ^ J * 2 ^ (J * a) := by rw [← pow_add]; ring_nf
          rw [this, pow_succ]
          nlinarith [Nat.zero_le (2 ^ J * (2 ^ (J * a) * 3 ^ a))]

/-- The class-window statement with all jumps `≤ J`. -/
def CapWin (J : ℕ) : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ D : ℕ, D % 8 = 3 ^ (k + 1) % 8 → D % 3 ≠ 0 → 3 ^ k < D →
    3 * D < 4 * 3 ^ k → InFJ J k D

/-- The class-window statement with height `≤ μ`. -/
def HeightWin (μ : ℕ) : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ D : ℕ, D % 8 = 3 ^ (k + 1) % 8 → D % 3 ≠ 0 → 3 ^ k < D →
    3 * D < 4 * 3 ^ k → InFH μ k D

theorem capWin_mono {J J' : ℕ} (hJ : J ≤ J') (H : CapWin J) : CapWin J' :=
  fun k hk D h8 h3 hlo hhi => (H k hk D h8 h3 hlo hhi).mono hJ

theorem winCover3_of_capWin {J : ℕ} (H : CapWin J) : WinCover3 3 :=
  fun k hk D h8 h3 hlo hhi => (H k hk D h8 h3 hlo (by omega)).inF

theorem capWin_of_heightWin {μ J : ℕ} (hμ : 3 * μ < 2 ^ (J + 1)) (H : HeightWin μ) : CapWin J :=
  fun k hk D h8 h3 hlo hhi => (H k hk D h8 h3 hlo hhi).inFJ hμ

/-- **The conjecture follows from the class-window statement with capped jumps** (any cap). -/
theorem coverage_of_capWin {J : ℕ} (H : CapWin J) : RelaxedCoverage :=
  coverage_of_winCover3 3 (winCover3_of_capWin H)

theorem coverage_of_heightWin {μ : ℕ} (H : HeightWin μ) : RelaxedCoverage :=
  coverage_of_capWin (capWin_of_heightWin (J := 3 * μ) (Nat.lt_pow_self (by norm_num) |>.trans
    (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))) H)

#print axioms InFJ.inF
#print axioms inFJ_succ_children
#print axioms inFJ_succ_odd
#print axioms InFH.inFJ
#print axioms InFJ.le
#print axioms coverage_of_capWin
#print axioms coverage_of_heightWin

end RelaxedCollatz.CapJump
