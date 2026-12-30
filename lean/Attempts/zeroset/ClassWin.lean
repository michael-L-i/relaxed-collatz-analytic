import RelaxedCollatz
import Attempts.dbns.Chains

/-!
# Track `zeroset`: the exact sufficient condition (class windows on runs of levels)

`F_k` = values of non-increasing staircases with exactly `k` terms (`Dbns.InF k`).
A *cell* of `n` is a pair `(a, h)`; its target is `D = 2^h - 3^a n`, and `Reach n` iff some target lies
in `F_a`.  If `n ≡ t (mod 2^J)` and `h ≥ J` then `D ≡ -3^a t (mod 2^J)`: the residue class of the
target, normalised by `3^a`, is the class of `-n`.

`ClassWinAt J t M0 k` : every `D` with `D ≡ -3^k t (mod 2^J)`, `3 ∤ D`, `3^k < D < (1 + 1/M0) 3^k`
lies in `F_k` ("the class-window at level `k` has no zero").

* `exists_window_run` : the levels `a` at which `2^h/3^a` falls in a given window `(c, c(1+1/M))`
  have bounded gaps (gap bound non-effective).
* `coverage_of_classWin_runs` : if the class-window is zero-free on arbitrarily long runs of
  consecutive levels (NOT necessarily at all levels), the conjecture holds.
* `coverage_of_classWin` : the all-levels version (the analogue of `Graded.coverage_of_winCover`
  for an arbitrary class `t mod 2^J`; graded's theorem is the union of the classes `n ≡ 1, 3 mod 8`).
* `coverage_of_winCover3` : the instance `n ≡ 5 (mod 8)`, i.e. `D ≡ 3^(k+1) (mod 8)`.

Nothing here proves the hypothesis.  COMPUTED (track report): `ClassWinAt 3 5 M0 k` for `M0 = 3`
(window `(1, 4/3)`) and `4 ≤ k ≤ 21`, the nearest zeros being the PROVED family `11·3^b + 2^v`
at ratio `> 1.463`.
-/

namespace RelaxedCollatz.ZeroSet

open RelaxedCollatz RelaxedCollatz.Dbns

/-- The class-window at level `k` contains no zero. -/
def ClassWinAt (J t M0 k : ℕ) : Prop :=
  ∀ D : ℕ, 2 ^ J ∣ D + 3 ^ k * t → D % 3 ≠ 0 → 3 ^ k < D → M0 * D < (M0 + 1) * 3 ^ k → InF k D

/-- One step of the window search started from an arbitrary pair `(X, Y)` with `Y ≤ X < 2Y`. -/
theorem window_pow_from (s t M X Y : ℕ) (hs : 0 < s) (hM : M * t < (M + 1) * s)
    (hXY : Y ≤ X) (hY : 0 < Y) (m0 : ℕ) (hm0 : X * s ^ m0 < Y * t ^ m0) :
    ∃ m, m ≤ m0 ∧ X * s ^ m < Y * t ^ m ∧ M * (Y * t ^ m) < (M + 1) * (X * s ^ m) := by
  classical
  have hex : ∃ m, X * s ^ m < Y * t ^ m := ⟨m0, hm0⟩
  set m := Nat.find hex with hm
  have hspec : X * s ^ m < Y * t ^ m := Nat.find_spec hex
  have hle : m ≤ m0 := Nat.find_min' hex hm0
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0] at hspec; simp at hspec; omega
    · exact h0
  have hmin : ¬ (X * s ^ (m - 1) < Y * t ^ (m - 1)) := Nat.find_min hex (by omega)
  push Not at hmin
  refine ⟨m, hle, hspec, ?_⟩
  obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [hm'] at hspec hmin ⊢
  simp only [Nat.add_sub_cancel] at hmin
  have hpos : 0 < X * s ^ m' := by
    have : 0 < X := by omega
    positivity
  calc M * (Y * t ^ (m' + 1)) = (M * t) * (Y * t ^ m') := by ring
    _ ≤ (M * t) * (X * s ^ m') := Nat.mul_le_mul_left _ hmin
    _ < ((M + 1) * s) * (X * s ^ m') := Nat.mul_lt_mul_of_pos_right hM hpos
    _ = (M + 1) * (X * s ^ (m' + 1)) := by ring

/-- **Windows recur with bounded gaps.**  For `c ≥ 1` and any `M` there is `G` such that every
run of levels `[a1, a1 + G]` contains a level `a` with `2^h/3^a ∈ (c, c(1 + 1/M))` for some `h`. -/
theorem exists_window_run (c M : ℕ) (hc : 1 ≤ c) :
    ∃ G, ∀ a1 : ℕ, ∃ a h, a1 ≤ a ∧ a ≤ a1 + G ∧ c * 3 ^ a < 2 ^ h ∧
      M * 2 ^ h < (M + 1) * (c * 3 ^ a) := by
  obtain ⟨a0, h0, -, hA, hB⟩ := exists_window 1 M le_rfl
  simp only [one_mul] at hA hB
  have hs : 0 < 3 ^ a0 := by positivity
  obtain ⟨m0, hm0⟩ := exists_pow_gt 2 (3 ^ a0) (2 ^ h0) hs (by omega)
  refine ⟨a0 * m0, fun a1 => ?_⟩
  -- bracket `c 3^a1` between consecutive powers of two
  have hX : 0 < c * 3 ^ a1 := by positivity
  obtain ⟨h1, hl, hu⟩ : ∃ h1, 2 ^ h1 ≤ c * 3 ^ a1 ∧ c * 3 ^ a1 < 2 ^ (h1 + 1) :=
    ⟨Nat.log 2 (c * 3 ^ a1), Nat.pow_log_le_self 2 hX.ne',
      Nat.lt_pow_succ_log_self (by norm_num) _⟩
  have hstart : c * 3 ^ a1 * (3 ^ a0) ^ m0 < 2 ^ h1 * (2 ^ h0) ^ m0 := by
    have h2 : c * 3 ^ a1 < 2 * 2 ^ h1 := by rw [pow_succ] at hu; omega
    have hp : 0 < (3 ^ a0) ^ m0 := by positivity
    calc c * 3 ^ a1 * (3 ^ a0) ^ m0 < 2 * 2 ^ h1 * (3 ^ a0) ^ m0 :=
          Nat.mul_lt_mul_of_pos_right h2 hp
      _ = 2 ^ h1 * (2 * (3 ^ a0) ^ m0) := by ring
      _ ≤ 2 ^ h1 * (2 ^ h0) ^ m0 := Nat.mul_le_mul_left _ hm0.le
  obtain ⟨m, hmle, h3, h4⟩ := window_pow_from (3 ^ a0) (2 ^ h0) M (c * 3 ^ a1) (2 ^ h1) hs hB hl
    (by positivity) m0 hstart
  refine ⟨a1 + a0 * m, h1 + h0 * m, by omega, ?_, ?_, ?_⟩
  · have := Nat.mul_le_mul_left a0 hmle; omega
  · rw [pow_add, pow_add, pow_mul, pow_mul]
    calc c * (3 ^ a1 * (3 ^ a0) ^ m) = c * 3 ^ a1 * (3 ^ a0) ^ m := by ring
      _ < 2 ^ h1 * (2 ^ h0) ^ m := h3
  · rw [pow_add, pow_add, pow_mul, pow_mul]
    calc M * (2 ^ h1 * (2 ^ h0) ^ m) < (M + 1) * (c * 3 ^ a1 * (3 ^ a0) ^ m) := h4
      _ = (M + 1) * (c * (3 ^ a1 * (3 ^ a0) ^ m)) := by ring

/-- A cell of `n` whose target lies in the window, read as a membership statement. -/
theorem reach_of_cell {J t M0 n a h : ℕ} (hn : 0 < n) (hcls : n % 2 ^ J = t % 2 ^ J)
    (ha : J + 1 ≤ a) (h1 : (n + 1) * 3 ^ a < 2 ^ h)
    (h2 : (M0 * (n + 1)) * 2 ^ h < (M0 * (n + 1) + 1) * ((n + 1) * 3 ^ a))
    (H : ClassWinAt J t M0 a) : Reach n := by
  have hexp : (n + 1) * 3 ^ a = 3 ^ a * n + 3 ^ a := by ring
  have h3pos : 0 < 3 ^ a := by positivity
  have hle : 3 ^ a * n ≤ 2 ^ h := by omega
  refine (reach_iff_inF hn).mpr ⟨a, h, hle, ?_⟩
  set D := 2 ^ h - 3 ^ a * n with hD
  have hDe : D + 3 ^ a * n = 2 ^ h := by omega
  -- `h ≥ J`
  have hJ : J ≤ h := by
    by_contra hh; push Not at hh
    have e1 : 2 ^ h < 2 ^ a := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have e2 : 2 ^ a ≤ 3 ^ a := Nat.pow_le_pow_left (by norm_num) a
    omega
  apply H D
  · -- residue class
    have hmod : (D + 3 ^ a * t) % 2 ^ J = (D + 3 ^ a * n) % 2 ^ J := by
      rw [Nat.add_mod, Nat.mul_mod, ← hcls, ← Nat.mul_mod, ← Nat.add_mod]
    apply Nat.dvd_of_mod_eq_zero
    rw [hmod, hDe]
    exact Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 hJ)
  · -- prime to 3
    intro h3
    have h3a : 3 ^ a * n % 3 = 0 := by
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      rw [pow_succ]; simp [Nat.mul_mod, Nat.mul_assoc]
    have := two_pow_mod_three_ne_zero h
    omega
  · omega
  · -- upper edge: `M0 2^h < (M0 (n+1) + 1) 3^a`
    have hpos : 0 < n + 1 := by omega
    have h2' : (n + 1) * (M0 * 2 ^ h) < (n + 1) * ((M0 * (n + 1) + 1) * 3 ^ a) := by
      calc (n + 1) * (M0 * 2 ^ h) = (M0 * (n + 1)) * 2 ^ h := by ring
        _ < (M0 * (n + 1) + 1) * ((n + 1) * 3 ^ a) := h2
        _ = (n + 1) * ((M0 * (n + 1) + 1) * 3 ^ a) := by ring
    have h3 := Nat.lt_of_mul_lt_mul_left h2'
    have e : (M0 + 1) * 3 ^ a + M0 * (3 ^ a * n) = (M0 * (n + 1) + 1) * 3 ^ a := by ring
    have e2 : M0 * D + M0 * (3 ^ a * n) = M0 * 2 ^ h := by rw [← Nat.mul_add, hDe]
    omega

/-- **Coverage from a class-window that is zero-free on arbitrarily long runs of levels.** -/
theorem coverage_of_classWin_runs (J t M0 : ℕ) (ht : t % 3 ≠ 0)
    (H : ∀ L : ℕ, ∃ k, ∀ k', k ≤ k' → k' ≤ k + L → ClassWinAt J t M0 k') : RelaxedCoverage := by
  refine relaxedCoverage_of_class23 J 0 (t : ℤ) (by omega) 0 ?_
  intro n hn h2 _
  have hcls : n % 2 ^ J = t % 2 ^ J := by
    have h2' : (n : ℤ) ≡ (t : ℤ) [ZMOD ((2 ^ J : ℕ) : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      have : ((2 ^ J : ℕ) : ℤ) = (2 : ℤ) ^ J := by push_cast; ring
      rw [this]
      have := dvd_neg.mpr h2
      simpa using this
    exact Int.natCast_modEq_iff.mp h2'
  obtain ⟨G, hG⟩ := exists_window_run (n + 1) (M0 * (n + 1)) (by omega)
  obtain ⟨k, hk⟩ := H (J + 1 + G)
  obtain ⟨a, h, ha1, ha2, h3, h4⟩ := hG (k + J + 1)
  exact reach_of_cell hn hcls (by omega) h3 h4 (hk a (by omega) (by omega))

/-- **Coverage from a zero-free class-window at all large levels.** -/
theorem coverage_of_classWin (J t M0 k0 : ℕ) (ht : t % 3 ≠ 0)
    (H : ∀ k, k0 ≤ k → ClassWinAt J t M0 k) : RelaxedCoverage :=
  coverage_of_classWin_runs J t M0 ht (fun _ => ⟨k0, fun k' hk' _ => H k' hk'⟩)

/-- The class of `n ≡ 5 (mod 8)`: targets `D ≡ 3^(k+1) (mod 8)`. -/
def WinCover3 (M0 : ℕ) : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ D : ℕ, D % 8 = 3 ^ (k + 1) % 8 → D % 3 ≠ 0 → 3 ^ k < D →
    M0 * D < (M0 + 1) * 3 ^ k → InF k D

theorem three_pow_mod_eight (k : ℕ) : 3 ^ k % 8 = 1 ∨ 3 ^ k % 8 = 3 := by
  induction k with
  | zero => left; rfl
  | succ k ih => rw [pow_succ]; omega

/-- **The conjecture follows from the window covering in the class `D ≡ 3^(k+1) (mod 8)`.** -/
theorem coverage_of_winCover3 (M0 : ℕ) (H : WinCover3 M0) : RelaxedCoverage := by
  refine coverage_of_classWin 3 5 M0 4 (by norm_num) (fun k hk D hdvd h3 hlo hhi => ?_)
  refine H k hk D ?_ h3 hlo hhi
  have h8 := three_pow_mod_eight k
  have hd : (D + 3 ^ k * 5) % 8 = 0 := Nat.mod_eq_zero_of_dvd (by simpa using hdvd)
  rw [pow_succ]
  omega

end RelaxedCollatz.ZeroSet

#print axioms RelaxedCollatz.ZeroSet.exists_window_run
#print axioms RelaxedCollatz.ZeroSet.coverage_of_classWin_runs
#print axioms RelaxedCollatz.ZeroSet.coverage_of_classWin
#print axioms RelaxedCollatz.ZeroSet.coverage_of_winCover3
