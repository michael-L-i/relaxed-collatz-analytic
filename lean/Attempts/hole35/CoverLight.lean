import Attempts.hole35.GoodPairLight
import Attempts.hole35.W2Light

/-!
# Track `hole35`, scoped attack round 34 (A561): `W2Light` implies coverage, inside the light development

Port of `Hole35.coverage_of_W2` (`Attempts/hole35/W2.lean`).  The window lemma is proved directly from `good_pair_M`
(elementary good pairs), replacing the library chain `exists_good_pair` (real logarithms) → `exists_window` →
`exists_window_run`.

* `window_c`            : for `c ≥ 1` and any `a1` there are `a ≥ a1`, `h` with `c·3^a < 2^h` and `c·2^h < (c+1)·c·3^a`.
* `growth_from`         : `(N+1)·3^a ≤ 4^a` for `a ≥ 4(N+1)`.
* `coverage_of_W2Light` : `W2Light → ∀ N > 0, ∃ v H, Steps N 1 v H` (every positive integer reaches 1 in the forward
  relaxed game).

`W2Light` itself is open.
-/

namespace RelaxedCollatz.Hole35Light

/-- **Window lemma** from good pairs. -/
theorem window_c (c a1 : ℕ) (hc : 1 ≤ c) :
    ∃ a h, a1 ≤ a ∧ c * 3 ^ a < 2 ^ h ∧ c * 2 ^ h < (c + 1) * (c * 3 ^ a) := by
  obtain ⟨a0, K0, hst, hM⟩ := good_pair_M c
  have hX : 0 < c * 3 ^ a1 := by positivity
  have hl := Nat.pow_log_le_self 2 hX.ne'
  generalize Nat.log 2 (c * 3 ^ a1) = h1 at hl
  have hspos : 0 < 3 ^ K0 := by positivity
  have hex : ∃ m, c * 3 ^ a1 * (3 ^ K0) ^ m < 2 ^ h1 * (2 ^ a0) ^ m := by
    obtain ⟨m, hm⟩ := exists_pow_gt' (c * 3 ^ a1) (3 ^ K0) (2 ^ a0) hspos (by omega)
    exact ⟨m, lt_of_lt_of_le hm (Nat.le_mul_of_pos_left _ (by positivity))⟩
  classical
  have hm' := Nat.find_spec hex
  have hm0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, pow_zero, pow_zero, mul_one, mul_one] at hm'
    omega
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hmin : ¬ (c * 3 ^ a1 * (3 ^ K0) ^ m < 2 ^ h1 * (2 ^ a0) ^ m) := Nat.find_min hex (by omega)
  rw [hm] at hm'
  have hmin' : 2 ^ h1 * (2 ^ a0) ^ m ≤ c * 3 ^ a1 * (3 ^ K0) ^ m := not_lt.mp hmin
  have e1 : c * 3 ^ (a1 + K0 * (m + 1)) = c * 3 ^ a1 * (3 ^ K0) ^ (m + 1) := by rw [pow_add, pow_mul]; ring
  have e2 : 2 ^ (h1 + a0 * (m + 1)) = 2 ^ h1 * (2 ^ a0) ^ (m + 1) := by rw [pow_add, pow_mul]
  refine ⟨a1 + K0 * (m + 1), h1 + a0 * (m + 1), Nat.le_add_right _ _, ?_, ?_⟩
  · rw [e1, e2]; exact hm'
  · rw [e1, e2]
    calc c * (2 ^ h1 * (2 ^ a0) ^ (m + 1)) = (2 ^ h1 * (2 ^ a0) ^ m) * (c * 2 ^ a0) := by rw [pow_succ]; ring
      _ ≤ (c * 3 ^ a1 * (3 ^ K0) ^ m) * (c * 2 ^ a0) := Nat.mul_le_mul_right _ hmin'
      _ < (c * 3 ^ a1 * (3 ^ K0) ^ m) * ((c + 1) * 3 ^ K0) := Nat.mul_lt_mul_of_pos_left hM (by positivity)
      _ = (c + 1) * (c * 3 ^ a1 * (3 ^ K0) ^ (m + 1)) := by rw [pow_succ]; ring

theorem pow_growth81 (m : ℕ) : (m + 1) * 81 ^ m ≤ 256 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc (m + 1 + 1) * 81 ^ (m + 1) = 81 * ((m + 2) * 81 ^ m) := by ring
      _ ≤ 81 * (2 * ((m + 1) * 81 ^ m)) := by apply Nat.mul_le_mul_left; nlinarith [Nat.zero_le (81 ^ m)]
      _ ≤ 81 * (2 * 256 ^ m) := by apply Nat.mul_le_mul_left; omega
      _ ≤ 256 ^ (m + 1) := by rw [pow_succ]; nlinarith [Nat.zero_le (256 ^ m)]

theorem growth_from {N a : ℕ} (ha : 4 * (N + 1) ≤ a) : (N + 1) * 3 ^ a ≤ 4 ^ a := by
  obtain ⟨d, rfl⟩ : ∃ d, a = 4 * (N + 1) + d := ⟨a - 4 * (N + 1), by omega⟩
  have h0 : (N + 1) * 3 ^ (4 * (N + 1)) ≤ 4 ^ (4 * (N + 1)) := by
    have := pow_growth81 (N + 1)
    have e1 : (3 : ℕ) ^ (4 * (N + 1)) = 81 ^ (N + 1) := by rw [pow_mul]; norm_num
    have e2 : (4 : ℕ) ^ (4 * (N + 1)) = 256 ^ (N + 1) := by rw [pow_mul]; norm_num
    rw [e1, e2]; nlinarith [Nat.zero_le (81 ^ (N + 1))]
  have h1 : 3 ^ d ≤ 4 ^ d := Nat.pow_le_pow_left (by norm_num) d
  calc (N + 1) * 3 ^ (4 * (N + 1) + d) = ((N + 1) * 3 ^ (4 * (N + 1))) * 3 ^ d := by rw [pow_add]; ring
    _ ≤ 4 ^ (4 * (N + 1)) * 4 ^ d := Nat.mul_le_mul h0 h1
    _ = 4 ^ (4 * (N + 1) + d) := by rw [pow_add]

/-- **`W2Light` implies coverage** (forward form). -/
theorem coverage_of_W2Light (hW : W2Light) : ∀ N : ℕ, 0 < N → ∃ v H, Steps N 1 v H := by
  intro N hN
  obtain ⟨a, h, ha1, hlo, hhi⟩ := window_c (2 * N + 1) (4 * (N + 1) + 9) (by omega)
  have hP : 0 < 3 ^ a := by positivity
  have hhi' : 2 ^ h < (2 * N + 2) * 3 ^ a := by
    have : (2 * N + 1) * 2 ^ h < (2 * N + 1) * ((2 * N + 2) * 3 ^ a) := by
      calc (2 * N + 1) * 2 ^ h < (2 * N + 1 + 1) * ((2 * N + 1) * 3 ^ a) := hhi
        _ = (2 * N + 1) * ((2 * N + 2) * 3 ^ a) := by ring
    exact Nat.lt_of_mul_lt_mul_left this
  have hh1 : 1 ≤ h := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · rw [h0, pow_zero] at hlo
      have : 1 ≤ (2 * N + 1) * 3 ^ a := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    · exact h0
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  rw [pow_succ] at hlo hhi'
  have hNl : N * 3 ^ a ≤ 2 ^ h' := by nlinarith
  have hNu : 2 ^ h' < (N + 1) * 3 ^ a := by nlinarith
  have hdiv : 2 ^ h' / 3 ^ a = N := Nat.div_eq_of_lt_le (by linarith) (by simpa [Nat.succ_eq_add_one] using hNu)
  have hmod : 2 ^ h' % 3 ^ a = 2 ^ h' - 3 ^ a * N := by
    have := Nat.mod_add_div (2 ^ h') (3 ^ a)
    rw [hdiv] at this
    omega
  have hB : Bq a ≤ 2 ^ h' % 3 ^ a := by
    rw [hmod]
    have hB2 := two_Bq a
    have e1 : (2 * N + 1) * 3 ^ a = 2 * (3 ^ a * N) + 3 ^ a := by ring
    rw [e1] at hlo
    omega
  have h2a : h' ≤ 2 * a := by
    have hg := growth_from (N := N) (a := a) (by omega)
    have : 2 ^ h' < 2 ^ (2 * a) := by
      calc 2 ^ h' < (N + 1) * 3 ^ a := hNu
        _ ≤ 4 ^ a := hg
        _ = 2 ^ (2 * a) := by rw [pow_mul]; norm_num
    exact le_of_lt ((Nat.pow_lt_pow_iff_right (by norm_num)).mp this)
  have hS := (w2light_iff_steps.mp hW) a h' (by omega) h2a hB
  rw [hdiv] at hS
  exact ⟨a, h', hS⟩

#print axioms window_c
#print axioms coverage_of_W2Light

/-- The user's backward game, same definition as `RelaxedCollatz.Reach` (`Basic.lean`): from 1 by `x ↦ 2x` and
`x ↦ (x − 1)/3`. -/
inductive Reach : ℕ → Prop
  | one : Reach 1
  | double {x : ℕ} : Reach x → Reach (2 * x)
  | third {x : ℕ} : 0 < x → Reach (3 * x + 1) → Reach x

theorem reach_of_steps {n m v H : ℕ} (h : Steps n m v H) : 0 < n → Reach m → Reach n := by
  induction h with
  | refl n => intro _ hm; exact hm
  | triple _ ih => intro hn hm; exact Reach.third hn (ih (by omega) hm)
  | @half n m v H hpar _ ih =>
    intro hn hm
    have h2 : n = 2 * (n / 2) := by omega
    rw [h2]
    exact Reach.double (ih (by omega) hm)

/-- **`W2Light` implies the relaxed conjecture in the user's formulation** (the statement of
`RelaxedCollatz.RelaxedCoverage`): every positive integer is reached from 1 by `x ↦ 2x` and `x ↦ (x − 1)/3`. -/
theorem relaxed_coverage_of_W2Light (hW : W2Light) : ∀ n : ℕ, 0 < n → Reach n := by
  intro n hn
  obtain ⟨v, H, hs⟩ := coverage_of_W2Light hW n hn
  exact reach_of_steps hs hn Reach.one

#print axioms relaxed_coverage_of_W2Light

end RelaxedCollatz.Hole35Light
