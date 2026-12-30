import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs
import Mathlib.Data.Nat.Log

/-!
# Track `hole35`, scoped attack round 33 (A560): good pairs, elementary proof

`exists_good_pair_elem`: for every `J` there are `a, K` with `3^K < 2^a` and `2·3^J·(2^a − 3^K) < 3^K`.
The library proves this (`Pow3Inf.exists_good_pair`) with real logarithms and a Dirichlet approximation; here it is
proved with integers only: pigeonhole on the buckets of `3^i / 2^(h_i)` in `[1, 2)`, then two cases.
Standalone (medium imports, about 1.5 GiB); needed to port `coverage_of_W2` to the light development.
-/

namespace RelaxedCollatz.Hole35Light

/-- Pigeonhole on ℕ: a map `{0, …, N} → {0, …, N − 1}` is not injective. -/
theorem nat_pigeonhole : ∀ (N : ℕ) (f : ℕ → ℕ), (∀ i, i ≤ N → f i < N) → ∃ i j, i < j ∧ j ≤ N ∧ f i = f j := by
  intro N
  induction N with
  | zero => intro f hf; exact absurd (hf 0 (le_refl 0)) (Nat.not_lt_zero _)
  | succ N ih =>
    intro f hf
    by_cases hex : ∃ i, i ≤ N ∧ f i = f (N + 1)
    · obtain ⟨i, hi, he⟩ := hex
      exact ⟨i, N + 1, by omega, le_refl _, he⟩
    · have hne : ∀ i, i ≤ N → f i ≠ f (N + 1) := fun i hi he => hex ⟨i, hi, he⟩
      have hg : ∀ i, i ≤ N → (if f (N + 1) < f i then f i - 1 else f i) < N := by
        intro i hi
        have h1 := hf i (by omega)
        have h2 := hf (N + 1) (le_refl _)
        have h3 := hne i hi
        split_ifs with h <;> omega
      obtain ⟨i, j, hij, hj, he⟩ := ih (fun i => if f (N + 1) < f i then f i - 1 else f i) hg
      refine ⟨i, j, hij, by omega, ?_⟩
      have h3 := hne i (by omega)
      have h4 := hne j hj
      split_ifs at he with h5 h6 h6 <;> omega

/-- Bernoulli-type growth (as `Dbns.pow_growth`). -/
theorem pow_growth' (s t : ℕ) (hst : s + 1 ≤ t) : ∀ m : ℕ, s ^ m * (s + m) ≤ s * t ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := pow_growth' s t hst m
    have hsm : s ^ m ≤ t ^ m := Nat.pow_le_pow_left (by omega) m
    have e1 : s ^ (m + 1) * (s + (m + 1)) = s * (s ^ m * (s + m)) + s * s ^ m := by ring
    have e2 : s * t ^ (m + 1) = s * (t ^ m * t) := by ring
    rw [e1, e2]
    have : s * (s ^ m * (s + m)) ≤ s * (s * t ^ m) := Nat.mul_le_mul_left _ ih
    have h3 : s * s ^ m ≤ s * t ^ m := Nat.mul_le_mul_left _ hsm
    have h4 : s * (s * t ^ m) + s * t ^ m ≤ s * (t ^ m * t) := by
      have : s * (t ^ m * t) = s * t ^ m * t := by ring
      rw [this]
      have := Nat.mul_le_mul_left (s * t ^ m) hst
      nlinarith
    omega

/-- A ratio `t/s > 1` has unbounded powers (as `Dbns.exists_pow_gt`). -/
theorem exists_pow_gt' (c s t : ℕ) (hs : 0 < s) (hst : s + 1 ≤ t) : ∃ m, c * s ^ m < t ^ m := by
  refine ⟨c * s + s, ?_⟩
  have h := pow_growth' s t hst (c * s + s)
  have e : s ^ (c * s + s) * (s + (c * s + s)) = s * (s ^ (c * s + s) * (c + 2)) := by ring
  rw [e] at h
  have h' := Nat.le_of_mul_le_mul_left h hs
  nlinarith [pow_pos hs (c * s + s)]

theorem two_pow_mod_three' (h : ℕ) : 2 ^ h % 3 = 1 ∨ 2 ^ h % 3 = 2 := by
  induction h with
  | zero => simp
  | succ h ih => rw [pow_succ]; omega

/-- Equal buckets give two-sided closeness. -/
theorem bucket_close {N P D P' D' : ℕ} (hP : 0 < P) (hP' : 0 < P') (h : N * D / P = N * D' / P') :
    N * D * P' < N * D' * P + P * P' ∧ N * D' * P < N * D * P' + P * P' := by
  have a0 : N * D / P * P ≤ N * D := Nat.div_mul_le_self _ _
  have a1 : N * D < (N * D / P + 1) * P := (Nat.div_lt_iff_lt_mul hP).mp (Nat.lt_succ_self _)
  have b0 : N * D' / P' * P' ≤ N * D' := Nat.div_mul_le_self _ _
  have b1 : N * D' < (N * D' / P' + 1) * P' := (Nat.div_lt_iff_lt_mul hP').mp (Nat.lt_succ_self _)
  rw [← h] at b0 b1
  generalize N * D / P = c at a0 a1 b0 b1
  constructor
  · nlinarith [Nat.mul_lt_mul_of_pos_right a1 hP', Nat.mul_le_mul_right P b0]
  · nlinarith [Nat.mul_lt_mul_of_pos_right b1 hP, Nat.mul_le_mul_right P' a0]

/-- **Good pairs with an arbitrary denominator.** -/
theorem good_pair_M (M : ℕ) : ∃ a K, 3 ^ K < 2 ^ a ∧ M * 2 ^ a < (M + 1) * 3 ^ K := by
  have hlo : ∀ i : ℕ, 2 ^ Nat.log 2 (3 ^ i) ≤ 3 ^ i := fun i => Nat.pow_log_le_self 2 (by positivity)
  have hhi : ∀ i : ℕ, 3 ^ i < 2 ^ (Nat.log 2 (3 ^ i) + 1) := fun i => Nat.lt_pow_succ_log_self (by norm_num) _
  have hf : ∀ i, i ≤ M + 1 →
      (M + 1) * (3 ^ i - 2 ^ Nat.log 2 (3 ^ i)) / 2 ^ Nat.log 2 (3 ^ i) < M + 1 := by
    intro i _
    have h1 := hlo i
    have h2 := hhi i
    rw [pow_succ] at h2
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  obtain ⟨i, j, hij, _, he⟩ := nat_pigeonhole (M + 1)
    (fun i => (M + 1) * (3 ^ i - 2 ^ Nat.log 2 (3 ^ i)) / 2 ^ Nat.log 2 (3 ^ i)) hf
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
  have hd : 1 ≤ d := by omega
  have hlo1 := hlo i
  have hlo2 := hlo (i + d)
  have hkey := bucket_close (N := M + 1) (by positivity) (by positivity) he
  generalize hhi_ : Nat.log 2 (3 ^ i) = hi at hkey hlo1
  generalize hhj_ : Nat.log 2 (3 ^ (i + d)) = hj at hkey hlo2
  -- A = 3^i = P + D,  A' = 3^(i+d) = P' + D'
  obtain ⟨D, hD⟩ : ∃ D, 3 ^ i = 2 ^ hi + D := ⟨3 ^ i - 2 ^ hi, by omega⟩
  obtain ⟨D', hD'⟩ : ∃ D', 3 ^ (i + d) = 2 ^ hj + D' := ⟨3 ^ (i + d) - 2 ^ hj, by omega⟩
  have eD : 3 ^ i - 2 ^ hi = D := by omega
  have eD' : 3 ^ (i + d) - 2 ^ hj = D' := by omega
  rw [eD, eD'] at hkey
  obtain ⟨k1, k2⟩ := hkey
  have hPpos : 0 < 2 ^ hi := by positivity
  have hP'pos : 0 < 2 ^ hj := by positivity
  have hApos : 0 < 3 ^ i := by positivity
  have hAj : 3 ^ (i + d) = 3 ^ i * 3 ^ d := pow_add 3 i d
  -- cross inequalities with T = 3^d * P
  have c1 : (M + 1) * 3 ^ i * 2 ^ hj < (M + 1) * 3 ^ i * (3 ^ d * 2 ^ hi) + 2 ^ hi * 2 ^ hj := by
    have e1 : (M + 1) * 3 ^ i * 2 ^ hj = (M + 1) * 2 ^ hi * 2 ^ hj + (M + 1) * D * 2 ^ hj := by rw [hD]; ring
    have e2 : (M + 1) * 3 ^ i * (3 ^ d * 2 ^ hi) = (M + 1) * 2 ^ hi * 2 ^ hj + (M + 1) * D' * 2 ^ hi := by
      rw [show (M + 1) * 3 ^ i * (3 ^ d * 2 ^ hi) = (M + 1) * (3 ^ i * 3 ^ d) * 2 ^ hi by ring, ← hAj, hD']; ring
    rw [e1, e2]; omega
  have c2 : (M + 1) * 3 ^ i * (3 ^ d * 2 ^ hi) < (M + 1) * 3 ^ i * 2 ^ hj + 2 ^ hi * 2 ^ hj := by
    have e1 : (M + 1) * 3 ^ i * 2 ^ hj = (M + 1) * 2 ^ hi * 2 ^ hj + (M + 1) * D * 2 ^ hj := by rw [hD]; ring
    have e2 : (M + 1) * 3 ^ i * (3 ^ d * 2 ^ hi) = (M + 1) * 2 ^ hi * 2 ^ hj + (M + 1) * D' * 2 ^ hi := by
      rw [show (M + 1) * 3 ^ i * (3 ^ d * 2 ^ hi) = (M + 1) * (3 ^ i * 3 ^ d) * 2 ^ hi by ring, ← hAj, hD']; ring
    rw [e1, e2]; omega
  have hPP : 2 ^ hi * 2 ^ hj ≤ 3 ^ i * 2 ^ hj := Nat.mul_le_mul_right _ hlo1
  have h3d : 3 ≤ 3 ^ d := by
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have : 1 ≤ 3 ^ d' := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]; omega
  rcases Nat.lt_trichotomy (3 ^ d * 2 ^ hi) (2 ^ hj) with hT | hT | hT
  · -- Case 1: 3^d P < P'
    obtain ⟨Y, hY⟩ : ∃ Y, 2 ^ hj = 3 ^ d * 2 ^ hi + Y := ⟨2 ^ hj - 3 ^ d * 2 ^ hi, by omega⟩
    have hNY : (M + 1) * Y < 2 ^ hj := by
      have h1 : 3 ^ i * ((M + 1) * Y) < 3 ^ i * 2 ^ hj := by
        have e : (M + 1) * 3 ^ i * 2 ^ hj = (M + 1) * 3 ^ i * (3 ^ d * 2 ^ hi) + 3 ^ i * ((M + 1) * Y) := by
          rw [hY]; ring
        rw [e] at c1; omega
      exact Nat.lt_of_mul_lt_mul_left h1
    have hPlt : 2 ^ hi < 2 ^ hj := by nlinarith
    have hlt : hi < hj := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hPlt
    obtain ⟨e, rfl⟩ : ∃ e, hj = hi + e := ⟨hj - hi, by omega⟩
    have hPe : 2 ^ (hi + e) = 2 ^ hi * 2 ^ e := pow_add 2 hi e
    refine ⟨e, d, ?_, ?_⟩
    · have : 2 ^ hi * 3 ^ d < 2 ^ hi * 2 ^ e := by rw [← hPe]; linarith
      exact Nat.lt_of_mul_lt_mul_left this
    · have hMY : M * Y < 3 ^ d * 2 ^ hi := by
        have e1 : (M + 1) * Y = M * Y + Y := by ring
        omega
      have : 2 ^ hi * (M * 2 ^ e) < 2 ^ hi * ((M + 1) * 3 ^ d) := by
        have e2 : 2 ^ hi * (M * 2 ^ e) = M * (3 ^ d * 2 ^ hi) + M * Y := by rw [← mul_assoc, mul_comm (2 ^ hi) M, mul_assoc, ← hPe, hY]; ring
        have e3 : 2 ^ hi * ((M + 1) * 3 ^ d) = M * (3 ^ d * 2 ^ hi) + 3 ^ d * 2 ^ hi := by ring
        rw [e2, e3]; omega
      exact Nat.lt_of_mul_lt_mul_left this
  · -- 3^d P = P' is impossible
    exfalso
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have e : 3 ^ (d' + 1) * 2 ^ hi = 3 * (3 ^ d' * 2 ^ hi) := by ring
    have := two_pow_mod_three' hj
    omega
  · -- Case 2: 3^d P > P'
    obtain ⟨Y, hY⟩ : ∃ Y, 3 ^ d * 2 ^ hi = 2 ^ hj + Y := ⟨3 ^ d * 2 ^ hi - 2 ^ hj, by omega⟩
    have hNY : (M + 1) * Y < 2 ^ hj := by
      have h1 : 3 ^ i * ((M + 1) * Y) < 3 ^ i * 2 ^ hj := by
        have e : (M + 1) * 3 ^ i * (3 ^ d * 2 ^ hi) = (M + 1) * 3 ^ i * 2 ^ hj + 3 ^ i * ((M + 1) * Y) := by
          rw [hY]; ring
        rw [e] at c2; omega
      exact Nat.lt_of_mul_lt_mul_left h1
    have hle : hi ≤ hj := by
      by_contra hcon
      have h2 : 2 ^ (hj + 1) ≤ 2 ^ hi := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ] at h2
      have h3 : 3 * 2 ^ hi ≤ 3 ^ d * 2 ^ hi := Nat.mul_le_mul_right _ h3d
      have h4 : Y ≤ (M + 1) * Y := Nat.le_mul_of_pos_left _ (by omega)
      omega
    obtain ⟨e, rfl⟩ : ∃ e, hj = hi + e := ⟨hj - hi, by omega⟩
    have hPe : 2 ^ (hi + e) = 2 ^ hi * 2 ^ e := pow_add 2 hi e
    have hst : 2 ^ e < 3 ^ d := by
      have : 2 ^ hi * 2 ^ e < 2 ^ hi * 3 ^ d := by rw [← hPe]; linarith
      exact Nat.lt_of_mul_lt_mul_left this
    have hNt : (M + 1) * 3 ^ d < (M + 2) * 2 ^ e := by
      have : 2 ^ hi * ((M + 1) * 3 ^ d) < 2 ^ hi * ((M + 2) * 2 ^ e) := by
        have e2 : 2 ^ hi * ((M + 1) * 3 ^ d) = (M + 1) * 2 ^ (hi + e) + (M + 1) * Y := by
          rw [show 2 ^ hi * ((M + 1) * 3 ^ d) = (M + 1) * (3 ^ d * 2 ^ hi) by ring, hY]; ring
        have e3 : 2 ^ hi * ((M + 2) * 2 ^ e) = (M + 1) * 2 ^ (hi + e) + 2 ^ (hi + e) := by rw [hPe]; ring
        rw [e2, e3]; omega
      exact Nat.lt_of_mul_lt_mul_left this
    have hspos : 0 < 2 ^ e := by positivity
    have hex : ∃ m, 2 * (2 ^ e) ^ m ≤ (3 ^ d) ^ m := by
      obtain ⟨m, hm⟩ := exists_pow_gt' 2 (2 ^ e) (3 ^ d) hspos (by omega)
      exact ⟨m, le_of_lt hm⟩
    classical
    have hm' : 2 * (2 ^ e) ^ Nat.find hex ≤ (3 ^ d) ^ Nat.find hex := Nat.find_spec hex
    have hm0 : Nat.find hex ≠ 0 := by
      intro h0
      rw [h0] at hm'
      simp at hm'
    obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hmin : ¬ (2 * (2 ^ e) ^ m ≤ (3 ^ d) ^ m) := Nat.find_min hex (by omega)
    rw [hm] at hm'
    have hVU : (3 ^ d) ^ m < 2 * (2 ^ e) ^ m := not_le.mp hmin
    have hVpos : 0 < (3 ^ d) ^ m := by positivity
    have ea : 2 ^ (1 + e * m) = 2 * (2 ^ e) ^ m := by rw [pow_add, pow_one, pow_mul]
    have eK : 3 ^ (d * m) = (3 ^ d) ^ m := pow_mul 3 d m
    refine ⟨1 + e * m, d * m, by rw [ea, eK]; exact hVU, ?_⟩
    rw [ea, eK]
    have hQ : 2 * (2 ^ e) ^ m * 2 ^ e ≤ (3 ^ d) ^ m * 3 ^ d := by
      have e1 : 2 * (2 ^ e) ^ (m + 1) = 2 * (2 ^ e) ^ m * 2 ^ e := by rw [pow_succ]; ring
      have e2 : (3 ^ d) ^ (m + 1) = (3 ^ d) ^ m * 3 ^ d := pow_succ _ _
      rw [← e1, ← e2]; exact hm'
    have hbig : (M + 1) * (2 * (2 ^ e) ^ m) < (M + 2) * (3 ^ d) ^ m := by
      have h1 : (M + 1) * (2 * (2 ^ e) ^ m) * 2 ^ e ≤ (3 ^ d) ^ m * ((M + 1) * 3 ^ d) := by
        calc (M + 1) * (2 * (2 ^ e) ^ m) * 2 ^ e = (M + 1) * (2 * (2 ^ e) ^ m * 2 ^ e) := by ring
          _ ≤ (M + 1) * ((3 ^ d) ^ m * 3 ^ d) := Nat.mul_le_mul_left _ hQ
          _ = (3 ^ d) ^ m * ((M + 1) * 3 ^ d) := by ring
      have h2 : (3 ^ d) ^ m * ((M + 1) * 3 ^ d) < (3 ^ d) ^ m * ((M + 2) * 2 ^ e) :=
        Nat.mul_lt_mul_of_pos_left hNt hVpos
      have h3 : (M + 1) * (2 * (2 ^ e) ^ m) * 2 ^ e < (M + 2) * (3 ^ d) ^ m * 2 ^ e := by
        calc (M + 1) * (2 * (2 ^ e) ^ m) * 2 ^ e ≤ (3 ^ d) ^ m * ((M + 1) * 3 ^ d) := h1
          _ < (3 ^ d) ^ m * ((M + 2) * 2 ^ e) := h2
          _ = (M + 2) * (3 ^ d) ^ m * 2 ^ e := by ring
      exact Nat.lt_of_mul_lt_mul_right h3
    have e4 : (M + 1) * (2 * (2 ^ e) ^ m) = M * (2 * (2 ^ e) ^ m) + 2 * (2 ^ e) ^ m := by ring
    have e5 : (M + 2) * (3 ^ d) ^ m = (M + 1) * (3 ^ d) ^ m + (3 ^ d) ^ m := by ring
    omega

/-- **Good pairs** (the statement of `Pow3Inf.exists_good_pair`), elementary proof. -/
theorem exists_good_pair_elem (J : ℕ) : ∃ a K, 3 ^ K < 2 ^ a ∧ 2 * 3 ^ J * (2 ^ a - 3 ^ K) < 3 ^ K := by
  obtain ⟨a, K, h1, h2⟩ := good_pair_M (2 * 3 ^ J)
  refine ⟨a, K, h1, ?_⟩
  rw [Nat.mul_sub]
  have e : (2 * 3 ^ J + 1) * 3 ^ K = 2 * 3 ^ J * 3 ^ K + 3 ^ K := by ring
  rw [e] at h2
  have hpos : 0 < 3 ^ K := by positivity
  omega

#print axioms nat_pigeonhole
#print axioms good_pair_M
#print axioms exists_good_pair_elem

end RelaxedCollatz.Hole35Light
