import Attempts.hole35.BottomForkLight
import Attempts.hole35.CoverLight

/-!
# Track `hole35`, round 112 (A639): one reachable class-five cell per `N` from the translation box `LemmaTWindow`

`LemmaTWindow m`: every `X ≡ 0 (mod 4)`, `3 ∤ X`, `2·3^m < X < (7/2)·3^m` satisfies `X ∈ F_m` or `X + 2·3^m ∈ F_m`
(a statement about staircase sums only — no power of 2).

* `steps_of_lemmaT` : if `LemmaTWindow m` holds for all `m ≥ m0`, then every `N ≡ 5 (mod 8)` reaches `1` in the forward relaxed game
  (`Steps N 1 k h` for some `k, h`), hence `Reach N` (`reach_of_steps`).

Proof: `window_c` with `c = 9N + 7` gives a level `k = m + 3` with a cell `D = 2^h − 3^k N` of phase in `(7/9, 8/9)`; its
`D1 = (D − 17·3^m)/2` lies in the box; the box gives one of the two branches of `class_five_fork_iff`; `reach_identity` turns
`D ∈ F_k` into a walk.  With `relaxedCoverage_of_class23` (library, J = 3, K = 0, t = 5) this gives the relaxed conjecture; that
last theorem needs the full Mathlib import and is not repeated here.  `LemmaTWindow` itself is OPEN.
-/

namespace RelaxedCollatz.Hole35Light

def LemmaTWindow (m : ℕ) : Prop :=
  ∀ X : ℕ, X % 4 = 0 → X % 3 ≠ 0 → 2 * 3 ^ m < X → 2 * X < 7 * 3 ^ m → InFL m X ∨ InFL m (X + 2 * 3 ^ m)

theorem not_three_dvd_two_pow (h : ℕ) : ¬ 3 ∣ 2 ^ h := by
  intro hd
  have key : ∀ n : ℕ, 2 ^ n % 3 = 1 ∨ 2 ^ n % 3 = 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; omega
  have := Nat.mod_eq_zero_of_dvd hd
  rcases key h with h1 | h1 <;> omega

/-- The class-five cell of phase `(7/9, 8/9)` at an arbitrarily high level, with its `D1`, and the fork step:
either branch of the translation box at `D1` yields a walk. -/
theorem cell_core (N a1 : ℕ) (hN : N % 8 = 5) :
    ∃ m h D1, a1 ≤ m ∧ 2 ^ h < (9 * N + 8) * (3 * 3 ^ m) ∧ D1 % 4 = 0 ∧ D1 % 3 ≠ 0 ∧ 2 * 3 ^ m < D1 ∧
      2 * D1 < 7 * 3 ^ m ∧ 2 * D1 + 17 * 3 ^ m + 27 * 3 ^ m * N = 2 ^ h ∧
      (InFL m D1 ∨ InFL m (D1 + 2 * 3 ^ m) → ∃ k H, Steps N 1 k H) := by
  obtain ⟨a, h, ha, hlo, hhi⟩ := window_c (9 * N + 7) (a1 + 2) (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
  have hm0 : a1 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  set P := 3 ^ m with hPdef
  have hPpos : 0 < P := by positivity
  have e1 : 3 ^ (m + 1) = 3 * P := by rw [pow_succ]; ring
  have e3 : 3 ^ (m + 3) = 27 * P := by rw [pow_add]; norm_num; ring
  have hhi' : 2 ^ h < (9 * N + 8) * 3 ^ (m + 1) := by
    have h1 : (9 * N + 7) * 2 ^ h < (9 * N + 7) * ((9 * N + 8) * 3 ^ (m + 1)) := by
      calc (9 * N + 7) * 2 ^ h < (9 * N + 7 + 1) * ((9 * N + 7) * 3 ^ (m + 1)) := hhi
        _ = (9 * N + 7) * ((9 * N + 8) * 3 ^ (m + 1)) := by ring
    exact Nat.lt_of_mul_lt_mul_left h1
  rw [e1] at hlo hhi'
  -- the cell
  have hNP : 27 * P * N ≤ 2 ^ h := by nlinarith
  set D := 2 ^ h - 27 * P * N with hD
  have hDeq : D + 27 * P * N = 2 ^ h := by omega
  have hDlo : 21 * P < D := by nlinarith
  have hDhi : D < 24 * P := by nlinarith
  have hh3 : 3 ≤ h := by
    by_contra hc
    push Not at hc
    have : 2 ^ h ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 21 ≤ 21 * P := by nlinarith
    omega
  -- parity, residue mod 8 and mod 3 of D
  have h8 : 8 ∣ 2 ^ h := by
    have : 2 ^ 3 ∣ 2 ^ h := Nat.pow_dvd_pow 2 hh3
    simpa using this
  have hN8 : 8 ∣ 27 * N + 17 := by omega
  have hprod : 8 ∣ P * (27 * N + 17) := Dvd.dvd.mul_left hN8 P
  have hsplit : D - 17 * P + P * (27 * N + 17) = 2 ^ h := by
    have : P * (27 * N + 17) = 27 * P * N + 17 * P := by ring
    omega
  have hD8 : 8 ∣ D - 17 * P := by
    have h8' : 8 ∣ (D - 17 * P) + P * (27 * N + 17) := by rw [hsplit]; exact h8
    exact (Nat.dvd_add_left hprod).mp h8'
  obtain ⟨t, ht⟩ := hD8
  set D1 := 4 * t with hD1
  have hD1eq : D = 2 * D1 + 17 * P := by omega
  have h3P : 3 ∣ P := by
    rw [hPdef]; exact dvd_pow_self 3 (by omega)
  have hD1mod3 : D1 % 3 ≠ 0 := by
    intro hc
    have h3D1 : 3 ∣ D1 := Nat.dvd_of_mod_eq_zero hc
    have : 3 ∣ 2 ^ h := by
      rw [← hDeq, hD1eq]
      exact Nat.dvd_add (Nat.dvd_add (Dvd.dvd.mul_left h3D1 2) (Dvd.dvd.mul_left h3P 17))
        (Dvd.dvd.mul_right (Dvd.dvd.mul_left h3P 27) N)
    exact not_three_dvd_two_pow h this
  refine ⟨m, h, D1, hm0, hhi', by omega, hD1mod3, by omega, by omega, by rw [← hPdef]; omega, fun hbox => ?_⟩
  -- the fork
  have hsize : D + 2 < 3 ^ (m + 3) := by rw [e3]; omega
  have heq : D + 3 ^ (m + 3) * N = 2 ^ h := by rw [e3]; omega
  have hD_in : InFL (m + 3) D := by
    rw [class_five_fork_iff hsize hh3 hN heq]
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
  -- the walk
  obtain ⟨l, hlen, hp, hc⟩ := hD_in
  refine ⟨m + 3, h, (reach_identity N 1 (m + 3) h).mpr ⟨l, hlen, hp, fun x hx => ?_, ?_⟩⟩
  · have h1 := two_pow_le_cOf l x hx
    have hPN : 0 < 27 * P * N := Nat.mul_pos (by omega) (by omega)
    have h2 : 2 ^ x < 2 ^ h := by rw [hc] at h1; omega
    exact le_of_lt ((Nat.pow_lt_pow_iff_right (by norm_num)).mp h2)
  · rw [hc]; linarith [heq]

theorem steps_of_lemmaT (m0 : ℕ) (hT : ∀ m, m0 ≤ m → LemmaTWindow m) (N : ℕ) (hN : N % 8 = 5) :
    ∃ k h, Steps N 1 k h := by
  obtain ⟨m, h, D1, hm, -, h4, h3, hlo, hhi, -, hfin⟩ := cell_core N m0 hN
  exact hfin (hT m hm D1 h4 h3 hlo hhi)

theorem reach_of_lemmaT (m0 : ℕ) (hT : ∀ m, m0 ≤ m → LemmaTWindow m) (N : ℕ) (hN : N % 8 = 5) : Reach N := by
  obtain ⟨k, h, hs⟩ := steps_of_lemmaT m0 hT N hN
  exact reach_of_steps hs (by omega) Reach.one

#print axioms steps_of_lemmaT
#print axioms reach_of_lemmaT

end RelaxedCollatz.Hole35Light
