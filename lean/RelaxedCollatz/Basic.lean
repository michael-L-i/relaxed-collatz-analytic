import Mathlib

/-!
# Relaxed coverage

Starting from `1`, the moves `x ↦ 2x` and `x ↦ (x - 1) / 3` (whenever the
result is a positive whole number, of any parity) reach
every positive integer.  See OEIS A127885.

The proof is in RelaxedCollatz.Coverage.
Nothing here proves the conjecture.
-/

namespace RelaxedCollatz

/-- `Reach n`: `n` can be obtained from `1` by the moves `x ↦ 2x` and
`x ↦ (x - 1) / 3`.  The second move is written from the target side:
if `3x + 1` is reachable and `x` is positive then `x` is reachable. -/
inductive Reach : ℕ → Prop
  | one : Reach 1
  | double {x : ℕ} : Reach x → Reach (2 * x)
  | third {x : ℕ} : 0 < x → Reach (3 * x + 1) → Reach x

/-- The relaxed coverage statement (OEIS A127885). -/
def RelaxedCoverage : Prop := ∀ n : ℕ, 0 < n → Reach n

/-- The ordinary Collatz step. -/
def step (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The ordinary Collatz conjecture. -/
def Collatz : Prop := ∀ n : ℕ, 0 < n → ∃ k : ℕ, step^[k] n = 1

theorem Reach.pos {n : ℕ} (h : Reach n) : 0 < n := by
  induction h with
  | one => exact Nat.one_pos
  | double _ ih => omega
  | third hx _ _ => exact hx

theorem reach_two_pow (a : ℕ) : Reach (2 ^ a) := by
  induction a with
  | zero => exact Reach.one
  | succ a ih => rw [pow_succ, mul_comm]; exact Reach.double ih

/-- Undoing a doubling: if `n` is even and `n / 2` is reachable, so is `n`. -/
theorem Reach.of_half {n : ℕ} (he : n % 2 = 0) (h : Reach (n / 2)) : Reach n := by
  have : n = 2 * (n / 2) := by omega
  rw [this]; exact Reach.double h

theorem step_pos {n : ℕ} (h : 0 < n) : 0 < step n := by
  unfold step; split <;> omega

/-- One ordinary Collatz step backwards preserves reachability. -/
theorem Reach.of_step {n : ℕ} (hn : 0 < n) (h : Reach (step n)) : Reach n := by
  unfold step at h
  split at h
  · exact Reach.of_half ‹_› h
  · exact Reach.third hn h

theorem reach_of_iterate (k : ℕ) : ∀ n : ℕ, 0 < n → step^[k] n = 1 → Reach n := by
  induction k with
  | zero => intro n _ h; have h1 : n = 1 := h; subst h1; exact Reach.one
  | succ k ih =>
    intro n hn h
    rw [Function.iterate_succ_apply] at h
    exact Reach.of_step hn (ih (step n) (step_pos hn) h)

/-- The ordinary Collatz conjecture implies relaxed coverage: an ordinary
orbit is a relaxed path. -/
theorem relaxedCoverage_of_collatz (h : Collatz) : RelaxedCoverage := by
  intro n hn
  obtain ⟨k, hk⟩ := h n hn
  exact reach_of_iterate k n hn hk

/-- The tripling move in the odd coordinate `m = 2x + 1`:
`x ↦ 3x + 1` is `m ↦ 3m`. -/
theorem odd_coord_triple (x : ℕ) : 2 * (3 * x + 1) + 1 = 3 * (2 * x + 1) := by ring

/-- Iterated tripling: `T^k(n) = (3^k (2n+1) - 1) / 2`, stated without division. -/
theorem triple_iterate (k n : ℕ) :
    2 * ((fun x => 3 * x + 1)^[k] n) + 1 = 3 ^ k * (2 * n + 1) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih]; ring

/-- If some iterate of tripling from `n` is reachable, so is `n`. -/
theorem Reach.of_triple_iterate (k : ℕ) :
    ∀ n : ℕ, 0 < n → Reach ((fun x => 3 * x + 1)^[k] n) → Reach n := by
  induction k with
  | zero => intro n _ h; simpa using h
  | succ k ih =>
    intro n hn h
    rw [Function.iterate_succ_apply] at h
    exact Reach.third hn (ih (3 * n + 1) (by omega) h)

/-- Small sanity examples. -/
theorem reach_five : Reach 5 := Reach.third (x := 5) (by norm_num) (reach_two_pow 4)

theorem reach_three : Reach 3 :=
  Reach.third (x := 3) (by norm_num) (Reach.double (x := 5) reach_five)

end RelaxedCollatz
