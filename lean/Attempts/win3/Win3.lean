import RelaxedCollatz
import Attempts.zeroset.ClassWin

/-!
# Track `win3`: what the class-window statement `WinCover3` is really needed for

`ZeroSet.WinCover3 M0` asks that EVERY `D ≡ 3^(k+1) (mod 8)`, `3 ∤ D`, `3^k < D < (1 + 1/M0) 3^k`
lies in `F_k`.  Coverage needs far less: one good cell per `n`.

* `cell_facts` : a cell `(a, h)` of `n ≡ 5 (mod 8)` with `2^h/3^a ∈ (n+1, (n+1)(1 + 1/(M0 (n+1))))`
  has its target `D = 2^h - 3^a n` in the class-window.
* `coverage_of_cells` : the window statement restricted to ANY family of targets `P k D` that
  eventually contains every cell of every fixed `n` implies the conjecture.
* `coverage_of_winCover3_small` : it suffices to treat, at level `k`, the targets that are exact
  cells of some `n ≤ N k`, for any `N` tending to infinity (so at most `N k` values of `D` per level).
* `coverage_of_winCover3_off` : it suffices to treat the targets that are NOT within 2-adic distance
  `2^(-K k)` of any rational point `-p/3^b` with `p, 3^b ≤ B k`, whenever `K k ≤ k` and
  `B k (n+1) < 2^(K k)` eventually for each `n` (e.g. `K k = k`, `B k = 2^(k/2)`).
* `coverage_of_winCover3_off_neg_three` : the instance "off shrinking neighbourhoods of `-3`".
* `inF_of_u` : `u ∈ F_k → 8u + 25·3^k ∈ F_(k+3)` (the low branch of the forced three-way split of
  a class-window target), and `inF_window_branches` (all three branches).

None of these proves the window statement.  The first three say that the hard set of `D` cannot be
removed by exempting neighbourhoods of the obstruction points: what is needed lives 2-adically at
the small NEGATIVE integers `-n` (`n ≡ 5 mod 8`), to full depth.
-/

namespace RelaxedCollatz.Win3

open RelaxedCollatz RelaxedCollatz.Dbns RelaxedCollatz.ZeroSet

/-- A window cell of `n ≡ 5 (mod 8)`: its target lies in the class-window. -/
theorem cell_facts {M0 n a h : ℕ} (hn5 : n % 8 = 5) (ha : 2 ≤ a) (h1 : (n + 1) * 3 ^ a < 2 ^ h)
    (h2 : (M0 * (n + 1)) * 2 ^ h < (M0 * (n + 1) + 1) * ((n + 1) * 3 ^ a)) :
    3 ^ a * n ≤ 2 ^ h ∧ (2 ^ h - 3 ^ a * n) % 8 = 3 ^ (a + 1) % 8 ∧ (2 ^ h - 3 ^ a * n) % 3 ≠ 0 ∧
      3 ^ a < 2 ^ h - 3 ^ a * n ∧ M0 * (2 ^ h - 3 ^ a * n) < (M0 + 1) * 3 ^ a := by
  have hexp : (n + 1) * 3 ^ a = 3 ^ a * n + 3 ^ a := by ring
  have h3pos : 0 < 3 ^ a := by positivity
  have hle : 3 ^ a * n ≤ 2 ^ h := by omega
  set D := 2 ^ h - 3 ^ a * n with hD
  have hDe : D + 3 ^ a * n = 2 ^ h := by omega
  refine ⟨hle, ?_, ?_, by omega, ?_⟩
  · -- class mod 8
    have h9 : 3 ^ 2 ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    have hh : 3 ≤ h := by
      by_contra hh; push Not at hh
      have : 2 ^ h ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hn1 : 3 ^ a ≤ (n + 1) * 3 ^ a := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have h8 : 2 ^ h % 8 = 0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 hh)
    have hm : (3 ^ a * n) % 8 = ((3 ^ a % 8) * (n % 8)) % 8 := Nat.mul_mod _ _ _
    have h3 := three_pow_mod_eight a
    rw [hn5] at hm
    rw [pow_succ]
    rcases h3 with h3 | h3 <;> rw [h3] at hm <;> omega
  · intro h3
    have h3a : 3 ^ a * n % 3 = 0 := by
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      rw [pow_succ]; simp [Nat.mul_mod, Nat.mul_assoc]
    have := two_pow_mod_three_ne_zero h
    omega
  · have hpos : 0 < n + 1 := by omega
    have h2' : (n + 1) * (M0 * 2 ^ h) < (n + 1) * ((M0 * (n + 1) + 1) * 3 ^ a) := by
      calc (n + 1) * (M0 * 2 ^ h) = (M0 * (n + 1)) * 2 ^ h := by ring
        _ < (M0 * (n + 1) + 1) * ((n + 1) * 3 ^ a) := h2
        _ = (n + 1) * ((M0 * (n + 1) + 1) * 3 ^ a) := by ring
    have h3 := Nat.lt_of_mul_lt_mul_left h2'
    have e : (M0 + 1) * 3 ^ a + M0 * (3 ^ a * n) = (M0 * (n + 1) + 1) * 3 ^ a := by ring
    have e2 : M0 * D + M0 * (3 ^ a * n) = M0 * 2 ^ h := by rw [← Nat.mul_add, hDe]
    omega

/-- **Coverage needs the window statement only on a family of targets that eventually contains
every cell of every fixed `n ≡ 5 (mod 8)`.** -/
theorem coverage_of_cells (M0 : ℕ) (P : ℕ → ℕ → Prop)
    (hP : ∀ n : ℕ, n % 8 = 5 → ∃ k0, ∀ k h, k0 ≤ k → 3 ^ k * n ≤ 2 ^ h → P k (2 ^ h - 3 ^ k * n))
    (H : ∀ k : ℕ, 4 ≤ k → ∀ D : ℕ, D % 8 = 3 ^ (k + 1) % 8 → D % 3 ≠ 0 → 3 ^ k < D →
      M0 * D < (M0 + 1) * 3 ^ k → P k D → InF k D) : RelaxedCoverage := by
  refine relaxedCoverage_of_class23 3 0 (5 : ℤ) (by norm_num) 0 ?_
  intro n hn h2 _
  have hn5 : n % 8 = 5 := by
    have : (8 : ℤ) ∣ (n : ℤ) - 5 := by simpa using h2
    omega
  obtain ⟨G, hG⟩ := exists_window_run (n + 1) (M0 * (n + 1)) (by omega)
  obtain ⟨k0, hk0⟩ := hP n hn5
  obtain ⟨a, h, ha1, -, h3, h4⟩ := hG (k0 + 4)
  obtain ⟨hle, c8, c3, clo, chi⟩ := cell_facts (M0 := M0) hn5 (by omega) h3 h4
  exact (reach_iff_inF hn).mpr ⟨a, h, hle,
    H a (by omega) _ c8 c3 clo chi (hk0 a h (by omega) hle)⟩

/-- **Only the cells of the small numbers are needed.**  For any `N` tending to infinity, the
window statement restricted, at level `k`, to the targets `D = 2^h - 3^k n` with `n ≤ N k`,
`n ≡ 5 (mod 8)` (at most `N k` values of `D` per level) implies the conjecture. -/
theorem coverage_of_winCover3_small (M0 : ℕ) (N : ℕ → ℕ)
    (hN : ∀ n : ℕ, ∃ k0, ∀ k, k0 ≤ k → n ≤ N k)
    (H : ∀ k : ℕ, 4 ≤ k → ∀ D : ℕ, 3 ^ k < D → M0 * D < (M0 + 1) * 3 ^ k →
      (∃ n h, n % 8 = 5 ∧ n ≤ N k ∧ D + 3 ^ k * n = 2 ^ h) → InF k D) : RelaxedCoverage := by
  refine coverage_of_cells M0 (fun k D => ∃ n h, n % 8 = 5 ∧ n ≤ N k ∧ D + 3 ^ k * n = 2 ^ h) ?_
    (fun k hk D _ _ hlo hhi hp => H k hk D hlo hhi hp)
  intro n hn5
  obtain ⟨k0, hk0⟩ := hN n
  exact ⟨k0, fun k h hk hle => ⟨n, h, hn5, hk0 k hk, by omega⟩⟩

/-- A cell of `n` is not 2-adically close to `-p/3^b` beyond the depth `log2 (3^b n + p)`. -/
theorem cell_not_near {n k h K b p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) (hK : K ≤ k)
    (hle : 3 ^ k * n ≤ 2 ^ h) (hbig : 3 ^ b * n + p < 2 ^ K) :
    ¬ (3 ^ b * (2 ^ h - 3 ^ k * n) ≡ 3 ^ k * p [MOD 2 ^ K]) := by
  intro hmod
  set D := 2 ^ h - 3 ^ k * n with hD
  have hDe : D + 3 ^ k * n = 2 ^ h := by omega
  -- `K ≤ h`
  have hKh : K ≤ h := by
    by_contra hh; push Not at hh
    have e1 : 2 ^ h < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have e2 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
    have e3 : 3 ^ k ≤ 3 ^ k * n := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hdvd : 2 ^ K ∣ 3 ^ b * D + 3 ^ b * (3 ^ k * n) := by
    have : 3 ^ b * D + 3 ^ b * (3 ^ k * n) = 3 ^ b * 2 ^ h := by rw [← Nat.mul_add, hDe]
    rw [this]
    exact Dvd.dvd.mul_left (pow_dvd_pow 2 hKh) _
  have h0 : 3 ^ k * p + 3 ^ b * (3 ^ k * n) ≡ 0 [MOD 2 ^ K] :=
    (hmod.symm.add_right _).trans ((Nat.modEq_zero_iff_dvd).mpr hdvd)
  have hd2 : 2 ^ K ∣ 3 ^ k * (3 ^ b * n + p) := by
    have := (Nat.modEq_zero_iff_dvd).mp h0
    have e : 3 ^ k * p + 3 ^ b * (3 ^ k * n) = 3 ^ k * (3 ^ b * n + p) := by ring
    rwa [e] at this
  have hcop : Nat.Coprime (2 ^ K) (3 ^ k) := Nat.Coprime.pow _ _ (by norm_num)
  have hd3 : 2 ^ K ∣ 3 ^ b * n + p := hcop.dvd_of_dvd_mul_left hd2
  have := Nat.le_of_dvd (by omega) hd3
  omega

/-- **The window statement off shrinking 2-adic neighbourhoods of the points `-p/3^b` suffices.**
`K k ≤ k` is the depth and `B k` bounds `p` and `3^b`; the only requirement is that
`B k (n + 1) < 2^(K k)` eventually, for each fixed `n`. -/
theorem coverage_of_winCover3_off (M0 : ℕ) (K B : ℕ → ℕ) (hKk : ∀ k, K k ≤ k)
    (hKB : ∀ n : ℕ, ∃ k0, ∀ k, k0 ≤ k → B k * (n + 1) < 2 ^ K k)
    (H : ∀ k : ℕ, 4 ≤ k → ∀ D : ℕ, D % 8 = 3 ^ (k + 1) % 8 → D % 3 ≠ 0 → 3 ^ k < D →
      M0 * D < (M0 + 1) * 3 ^ k →
      (∀ b p : ℕ, 1 ≤ p → p ≤ B k → 3 ^ b ≤ B k → ¬ (3 ^ b * D ≡ 3 ^ k * p [MOD 2 ^ K k])) →
      InF k D) : RelaxedCoverage := by
  refine coverage_of_cells M0 (fun k D => ∀ b p : ℕ, 1 ≤ p → p ≤ B k → 3 ^ b ≤ B k →
    ¬ (3 ^ b * D ≡ 3 ^ k * p [MOD 2 ^ K k])) ?_ H
  intro n hn5
  obtain ⟨k0, hk0⟩ := hKB n
  refine ⟨k0, fun k h hk hle b p hp hpB hbB => ?_⟩
  refine cell_not_near (by omega) hp (hKk k) hle ?_
  have h1 := hk0 k hk
  have h2 : 3 ^ b * n + p ≤ B k * n + B k := Nat.add_le_add (Nat.mul_le_mul_right _ hbB) hpB
  have h3 : B k * (n + 1) = B k * n + B k := by ring
  omega

/-- The instance with the single point `-3` (the only small negative integer `≡ 5 mod 8`):
the class-window statement is needed only for `D ≢ 3^(k+1) (mod 2^(K k))`, for any depth function
`K k ≤ k` tending to infinity. -/
theorem coverage_of_winCover3_off_neg_three (M0 : ℕ) (K : ℕ → ℕ) (hKk : ∀ k, K k ≤ k)
    (hK : ∀ m : ℕ, ∃ k0, ∀ k, k0 ≤ k → m < 2 ^ K k)
    (H : ∀ k : ℕ, 4 ≤ k → ∀ D : ℕ, D % 8 = 3 ^ (k + 1) % 8 → D % 3 ≠ 0 → 3 ^ k < D →
      M0 * D < (M0 + 1) * 3 ^ k → ¬ (D ≡ 3 ^ (k + 1) [MOD 2 ^ K k]) → InF k D) :
    RelaxedCoverage := by
  refine coverage_of_winCover3_off M0 K (fun _ => 3) hKk ?_ ?_
  · intro n
    obtain ⟨k0, hk0⟩ := hK (3 * (n + 1))
    exact ⟨k0, fun k hk => hk0 k hk⟩
  · intro k hk D c8 c3 clo chi hoff
    refine H k hk D c8 c3 clo chi ?_
    have := hoff 0 3 (by norm_num) (by norm_num) (by norm_num)
    simpa [pow_succ] using this

/-- The low branch of the forced three-way split: `u ∈ F_k → 8u + 25·3^k ∈ F_(k+3)`. -/
theorem inF_of_u {k u : ℕ} (H : InF k u) : InF (k + 3) (8 * u + 25 * 3 ^ k) := by
  have s1 : InF k (2 ^ 1 * u) := H.shift 1
  have s2 := inF_horner s1 0
  have s3 := inF_horner s2 2
  have s4 := inF_horner s3 0
  have e : 2 ^ 0 * (2 ^ 2 * (2 ^ 0 * (2 ^ 1 * u + 3 ^ k) + 3 ^ (k + 1)) + 3 ^ (k + 1 + 1)) =
      8 * u + 25 * 3 ^ k := by ring
  rw [e] at s4
  exact s4

/-- All three branches: a class-window target `D = 8m + 3^(k+2)` at level `k+3` is a member as
soon as one of `2m - 3^(k+1)`, `4m - 3^(k+1)`, `8m - 3^(k+1)` is a member at level `k+1`. -/
theorem inF_window_branches {k m j : ℕ} (hj : j ≤ 2) (hm : 3 ^ (k + 1) ≤ 2 ^ (j + 1) * m)
    (H : InF (k + 1) (2 ^ (j + 1) * m - 3 ^ (k + 1))) : InF (k + 3) (8 * m + 3 ^ (k + 2)) := by
  have s1 := inF_horner H (2 - j)
  have s2 := inF_horner s1 0
  have e1 : 2 ^ (j + 1) * m - 3 ^ (k + 1) + 3 ^ (k + 1) = 2 ^ (j + 1) * m := by omega
  have e2 : 2 ^ (2 - j) * (2 ^ (j + 1) * m) = 8 * m := by
    rw [← mul_assoc, ← pow_add]
    have : 2 - j + (j + 1) = 3 := by omega
    rw [this]; norm_num
  rw [e1, e2] at s2
  simpa using s2

end RelaxedCollatz.Win3

#print axioms RelaxedCollatz.Win3.coverage_of_cells
#print axioms RelaxedCollatz.Win3.coverage_of_winCover3_small
#print axioms RelaxedCollatz.Win3.coverage_of_winCover3_off
#print axioms RelaxedCollatz.Win3.coverage_of_winCover3_off_neg_three
#print axioms RelaxedCollatz.Win3.inF_of_u
#print axioms RelaxedCollatz.Win3.inF_window_branches
