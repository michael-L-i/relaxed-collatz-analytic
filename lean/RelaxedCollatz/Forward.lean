import RelaxedCollatz.Basic
import RelaxedCollatz.Structure

/-!
# Forward paths and stuck numbers

The relaxed moves read forwards: from `x` one may go to `3x + 1` (any `x`) or to `x / 2`
(even `x`).  `Fwd n m` says that `m` is reached from `n` by such moves.  Reachability from `1`
(`Reach`) is the same as having a forward path to `1` (`reach_iff_fwd_one`).

`NoDescent n` ("`n` is stuck") says no forward path from `n` goes below `n`.  The conjecture is
equivalent to: no `n ≥ 2` is stuck (`relaxedCoverage_iff_descent`).

This file is the shared core of the proof-search tracks in `Attempts/`; before it existed each
track carried its own copy of these definitions.

## Main definitions

* `Fwd n m`: forward reachability.
* `NoDescent n`: no forward path from `n` goes below `n`.
* `IsSink z`: every forward descendant of `z` has a forward path back to `z`.
* `NoSink`: no stuck number `≥ 2` is a sink.

## Main statements

* `reach_iff_fwd_one`: for `n > 0`, `Reach n ↔ Fwd n 1`.
* `relaxedCoverage_iff_descent`: coverage holds iff no `n ≥ 2` is stuck.
* `exists_noDescent_of_unreach`: every unreachable number flows forward into a stuck number.
* `noDescent_mod_four`: a stuck `n ≥ 2` is `3 mod 4`.
-/

namespace RelaxedCollatz

/-! ## Forward paths -/

/-- Relaxed forward reachability: `Fwd n m` holds if `m` is reached from `n` by the moves
`x ↦ 3x + 1` (any `x`) and `x ↦ x / 2` (even `x`). -/
inductive Fwd : ℕ → ℕ → Prop
  | refl (n : ℕ) : Fwd n n
  | triple {n m : ℕ} : Fwd (3 * n + 1) m → Fwd n m
  | half {n m : ℕ} : n % 2 = 0 → Fwd (n / 2) m → Fwd n m

theorem Fwd.trans {a b c : ℕ} (h1 : Fwd a b) (h2 : Fwd b c) : Fwd a c := by
  induction h1 with
  | refl => exact h2
  | triple _ ih => exact Fwd.triple (ih h2)
  | half he _ ih => exact Fwd.half he (ih h2)

/-- Forward moves preserve positivity. -/
theorem Fwd.pos {n m : ℕ} (h : Fwd n m) : 0 < n → 0 < m := by
  induction h with
  | refl => exact id
  | triple _ ih => intro _; exact ih (by omega)
  | half he _ ih => intro hn; exact ih (by omega)

/-- One tripling move. -/
theorem Fwd.step_triple (n : ℕ) : Fwd n (3 * n + 1) := Fwd.triple (Fwd.refl _)

/-- One halving move. -/
theorem Fwd.step_half {n : ℕ} (h : n % 2 = 0) : Fwd n (n / 2) := Fwd.half h (Fwd.refl _)

/-- Reachability is inherited backwards along forward paths. -/
theorem reach_of_fwd {n m : ℕ} (h : Fwd n m) : 0 < n → Reach m → Reach n := by
  induction h with
  | refl => exact fun _ h => h
  | @triple n m _ ih => intro hn hm; exact Reach.third hn (ih (by omega) hm)
  | @half n m he _ ih => intro hn hm; exact Reach.of_half he (ih (by omega) hm)

/-- A reachable number has a forward path to `1`. -/
theorem fwd_one_of_reach {n : ℕ} (h : Reach n) : Fwd n 1 := by
  induction h with
  | one => exact Fwd.refl 1
  | @double x _ ih =>
    refine Fwd.half (by omega) ?_
    rwa [Nat.mul_div_cancel_left x (by norm_num)]
  | third _ _ ih => exact Fwd.triple ih

/-- **Reachability is forward reachability of `1`.** -/
theorem reach_iff_fwd_one {n : ℕ} (hn : 0 < n) : Reach n ↔ Fwd n 1 :=
  ⟨fwd_one_of_reach, fun h => reach_of_fwd h hn Reach.one⟩

/-- `2^d y` halves down to `y`. -/
theorem fwd_two_pow_mul (y : ℕ) : ∀ d : ℕ, Fwd (2 ^ d * y) y
  | 0 => by simpa using Fwd.refl y
  | d + 1 => by
    refine Fwd.half
      (by rw [pow_succ, mul_comm (2 ^ d) 2, mul_assoc]; exact Nat.mul_mod_right 2 _) ?_
    have : 2 ^ (d + 1) * y / 2 = 2 ^ d * y := by
      rw [pow_succ, mul_comm (2 ^ d) 2, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [this]; exact fwd_two_pow_mul y d

/-- Iterated tripling is a forward path. -/
theorem fwd_triple_iter (k n : ℕ) : Fwd n ((fun x => 3 * x + 1)^[k] n) := by
  induction k generalizing n with
  | zero => exact Fwd.refl n
  | succ k ih => rw [Function.iterate_succ_apply]; exact Fwd.triple (ih _)

/-- **Tower path.** `2^k q - 1 → 3^k q - 1` by `k` rounds of (triple, halve). -/
theorem fwd_tower : ∀ (k q : ℕ), 1 ≤ q → Fwd (2 ^ k * q - 1) (3 ^ k * q - 1)
  | 0, q, _ => by simpa using Fwd.refl (q - 1)
  | k + 1, q, hq => by
    have hpos : 1 ≤ 2 ^ k * q := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h1 : 3 * (2 ^ (k + 1) * q - 1) + 1 = 2 * (2 ^ k * (3 * q) - 1) := by
      rw [pow_succ]
      have : 1 ≤ 2 ^ k * (3 * q) := by nlinarith
      zify [hpos, this, (by nlinarith : 1 ≤ 2 ^ k * 2 * q)]
      ring
    have ih := fwd_tower k (3 * q) (by omega)
    refine Fwd.triple ?_
    rw [h1]
    refine Fwd.half (Nat.mul_mod_right 2 _) ?_
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    have : 3 ^ k * (3 * q) = 3 ^ (k + 1) * q := by rw [pow_succ]; ring
    rwa [this] at ih

/-- **Last step of a path.** A non-trivial forward path into `b` enters `b` from `2b` (a halving)
or from some `p` with `3p + 1 = b` (a tripling), and that predecessor is in the cloud. -/
theorem fwd_last {a b : ℕ} (h : Fwd a b) (hne : a ≠ b) :
    ∃ p, Fwd a p ∧ (p = 2 * b ∨ 3 * p + 1 = b) := by
  induction h with
  | refl => exact absurd rfl hne
  | @triple n m h ih =>
    by_cases he : 3 * n + 1 = m
    · exact ⟨n, Fwd.refl n, Or.inr he⟩
    · obtain ⟨p, hp, hp'⟩ := ih he
      exact ⟨p, Fwd.triple hp, hp'⟩
  | @half n m hev h ih =>
    by_cases he : n / 2 = m
    · exact ⟨n, Fwd.refl n, Or.inl (by omega)⟩
    · obtain ⟨p, hp, hp'⟩ := ih he
      exact ⟨p, Fwd.half hev hp, hp'⟩

/-- Multiples of `3` in a forward cloud: the only way to reach a multiple of `3` is by halvings
from the start, so `a = 2^k b`. -/
theorem fwd_dvd_three {a b : ℕ} (h : Fwd a b) (h3 : 3 ∣ b) : ∃ k, a = 2 ^ k * b := by
  induction h with
  | refl n => exact ⟨0, by simp⟩
  | @triple n m _ ih =>
    obtain ⟨k, hk⟩ := ih h3
    exfalso
    have : 3 ∣ 3 * n + 1 := hk ▸ Dvd.dvd.mul_left h3 _
    omega
  | @half n m hev _ ih =>
    obtain ⟨k, hk⟩ := ih h3
    exact ⟨k + 1, by rw [pow_succ, mul_comm (2 ^ k) 2, mul_assoc]; omega⟩

/-! ## Stuck numbers -/

/-- `n` is stuck: no forward path from `n` goes below `n`. -/
def NoDescent (n : ℕ) : Prop := ∀ m, Fwd n m → n ≤ m

/-- A stuck number `n ≥ 2` is unreachable. -/
theorem not_reach_of_noDescent {n : ℕ} (hn : 2 ≤ n) (h : NoDescent n) : ¬ Reach n :=
  fun hr => by have := h 1 (fwd_one_of_reach hr); omega

/-- A least unreachable number has no forward path below itself. -/
theorem noDescent_of_least {n : ℕ} (hn : 0 < n) (hs : ∀ m, 0 < m → m < n → Reach m)
    (hnr : ¬ Reach n) : NoDescent n := by
  intro m hm
  by_contra hlt
  push Not at hlt
  exact hnr (reach_of_fwd hm hn (hs m (hm.pos hn) hlt))

/-- **Coverage ⇔ no number `n ≥ 2` is stuck.** -/
theorem relaxedCoverage_iff_descent : RelaxedCoverage ↔ ∀ n, 2 ≤ n → ¬ NoDescent n := by
  constructor
  · intro hc n hn hnd
    exact not_reach_of_noDescent hn hnd (hc n (by omega))
  · intro h
    by_contra hcov
    obtain ⟨n, hn, hnr, _, hs⟩ := least_unreachable_mod_four hcov
    have h2 : 2 ≤ n := by
      by_contra hlt
      have : n = 1 := by omega
      exact hnr (this ▸ Reach.one)
    exact h n h2 (noDescent_of_least hn hs hnr)

/-- Every unreachable `u` has, in its forward cloud, an unreachable stuck number
(the least element of the cloud). -/
theorem exists_noDescent_of_unreach {u : ℕ} (hu : 0 < u) (hnr : ¬ Reach u) :
    ∃ z, Fwd u z ∧ 2 ≤ z ∧ ¬ Reach z ∧ NoDescent z := by
  classical
  have hex : ∃ m, Fwd u m := ⟨u, Fwd.refl u⟩
  have hz : Fwd u (Nat.find hex) := Nat.find_spec hex
  have hzr : ¬ Reach (Nat.find hex) := fun hr => hnr (reach_of_fwd hz hu hr)
  have hzpos : 0 < Nat.find hex := hz.pos hu
  refine ⟨Nat.find hex, hz, ?_, hzr, ?_⟩
  · by_contra hlt
    have : Nat.find hex = 1 := by omega
    exact hzr (this ▸ Reach.one)
  · intro m hm
    exact Nat.find_min' hex (hz.trans hm)

/-- A stuck `n ≥ 2` is `3 mod 4`. -/
theorem noDescent_mod_four {n : ℕ} (hn : 2 ≤ n) (hnd : NoDescent n) : n % 4 = 3 := by
  have hodd : n % 2 = 1 := by
    by_contra hev
    have := hnd (n / 2) (Fwd.half (by omega) (Fwd.refl _))
    omega
  by_contra h3
  have h1 : n % 4 = 1 := by omega
  have hp : Fwd n ((3 * n + 1) / 2 / 2) :=
    Fwd.triple (Fwd.half (by omega) (Fwd.half (by omega) (Fwd.refl _)))
  have := hnd _ hp
  omega

/-! ## Sinks -/

/-- `z` is a sink: every forward descendant of `z` has a forward path back to `z`. -/
def IsSink (z : ℕ) : Prop := ∀ y, Fwd z y → Fwd y z

/-- There is no stuck sink `≥ 2`. -/
def NoSink : Prop := ∀ s, 2 ≤ s → NoDescent s → ¬ IsSink s

end RelaxedCollatz
