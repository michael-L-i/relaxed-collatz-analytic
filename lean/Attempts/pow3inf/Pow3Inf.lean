import RelaxedCollatz

/-!
# Track `pow3inf` (2026-12-01): infinitely many reachable powers of three, reduced to a
# representation theorem for staircase sums

`C` = the set of staircase sums `cOf l` (`l` non-increasing), i.e. all
`∑_{i<k} 3^i 2^(g_i)` with `g_0 ≥ g_1 ≥ … ≥ g_{k-1} ≥ 0`.  Length-free.

Main results (all parameters, no `sorry`):
* `three_pow_length_le`: `3^|l| ≤ 2 cOf l + 1` (a staircase sum is at least a repunit).
* `reach_pow_three_of_inC`: if `2^a = 3^K + cOf l` with `|l| ≤ K` then `Reach (3^(K - |l|))`.
* `exists_good_pair`: for every `J` there are `a, K` with `3^K < 2^a` and
  `2·3^J (2^a - 3^K) < 3^K`  (one-sided Diophantine approximation of `log₂ 3`, from Dirichlet).
* `pow3_inf_of_inC_pairs`: if every positive `2^a - 3^K` (`K ≥ 2`) is a staircase sum, then
  `∀ N, ∃ j ≥ N, Reach (3^j)`.  The length of the representation is never prescribed: it is
  forced to be small by the size of `2^a - 3^K`.
* `pow3_inf_of_cover`: the same conclusion from the length-free covering statement
  `S5 ⊆ C`: every `D` with `D ≡ 5, 7 (mod 8)` and `3 ∤ D` is a staircase sum.
  (COMPUTED true for `D ≤ 4·10^8`; it is false without the mod-8 condition, see the report.)
-/

namespace RelaxedCollatz.Pow3Inf

open RelaxedCollatz

/-! `InC`, `two_pow_le_cOf`, `cOf_mod_three_ne_zero`, `two_pow_mod_three_ne_zero` are the shared
ones from `RelaxedCollatz/Stair.lean`. -/

/-- A `k`-term staircase sum is at least the repunit `(3^k - 1)/2`. -/
theorem three_pow_length_le : ∀ l : List ℕ, 3 ^ l.length ≤ 2 * cOf l + 1
  | [] => by simp [cOf]
  | h :: t => by
    have ih := three_pow_length_le t
    have : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    simp only [cOf, List.length_cons, pow_succ]
    omega

/-- **Reduction.** A staircase representation of `2^a - 3^K` of length `≤ K` gives
`Reach (3^(K - |l|))`. -/
theorem reach_pow_three_of_inC {a K : ℕ} {l : List ℕ} (hp : l.Pairwise (· ≥ ·))
    (hK : l.length ≤ K) (he : 2 ^ a = 3 ^ K + cOf l) : Reach (3 ^ (K - l.length)) := by
  rw [reach_iff_hasFormula (by positivity)]
  refine ⟨a, l, hp, ?_, ?_⟩
  · intro h hh
    have h1 := two_pow_le_cOf l hh
    have h2 : 1 ≤ 3 ^ K := Nat.one_le_pow _ _ (by norm_num)
    have : 2 ^ h < 2 ^ a := by omega
    exact le_of_lt ((Nat.pow_lt_pow_iff_right (by norm_num)).mp this)
  · rw [he, ← pow_add, Nat.add_sub_cancel' hK]

/-- Size forces the length: if `2·3^J·D < 3^K` and `0 < D = cOf l`, then `|l| + J ≤ K`. -/
theorem length_add_le {l : List ℕ} {J K : ℕ} (hpos : 0 < cOf l)
    (h : 2 * 3 ^ J * cOf l < 3 ^ K) : l.length + J ≤ K := by
  have h1 := three_pow_length_le l
  have h3 : 3 ^ (l.length + J) ≤ (2 * cOf l + 1) * 3 ^ J := by
    rw [pow_add]; exact Nat.mul_le_mul_right _ h1
  have h4 : 3 ^ J ≤ 2 * 3 ^ J * cOf l := by
    have : 1 * 3 ^ J ≤ (2 * cOf l) * 3 ^ J := Nat.mul_le_mul_right _ (by omega)
    calc 3 ^ J = 1 * 3 ^ J := by ring
      _ ≤ (2 * cOf l) * 3 ^ J := this
      _ = 2 * 3 ^ J * cOf l := by ring
  have h5 : (2 * cOf l + 1) * 3 ^ J = 2 * 3 ^ J * cOf l + 3 ^ J := by ring
  have h6 : 3 ^ (l.length + J) < 3 ^ (K + 1) := by rw [pow_succ]; omega
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 3)).mp h6
  omega

theorem three_pow_mod_eight (K : ℕ) : 3 ^ K % 8 = 1 ∨ 3 ^ K % 8 = 3 := by
  induction K with
  | zero => left; rfl
  | succ K ih => rw [pow_succ]; omega

/-! ## One-sided Diophantine approximation of `log₂ 3` -/

/-- `θ = log₂ 3`. -/
noncomputable def θ : ℝ := Real.logb 2 3

theorem two_rpow_theta_mul (K : ℕ) : (2:ℝ) ^ ((K:ℝ) * θ) = 3 ^ K := by
  rw [mul_comm, Real.rpow_mul (by norm_num), θ,
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num), Real.rpow_natCast]

theorem one_lt_theta : 1 < θ := by
  have := Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num : (0:ℝ) < 2)
    (by norm_num : (2:ℝ) < 3)
  rwa [Real.logb_self_eq_one (by norm_num)] at this

/-- `log₂ 3` is irrational, in the form needed: `k θ ≠ j` for `k ≥ 1`. -/
theorem theta_mul_ne (k j : ℕ) (hk : 1 ≤ k) : (k:ℝ) * θ ≠ j := by
  intro h
  have e : (3:ℝ) ^ k = 2 ^ j := by rw [← two_rpow_theta_mul, h, Real.rpow_natCast]
  have e' : 3 ^ k = 2 ^ j := by exact_mod_cast e
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have : 1 < 3 ^ k := Nat.one_lt_pow (by omega) (by norm_num)
    simp at e'; omega
  · have h2 : 2 ∣ 3 ^ k := by rw [e']; exact dvd_pow_self 2 (by omega)
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
    omega

/-- **One-sided approximation.** For every `δ > 0` there are naturals `a, K` with
`0 < a - K log₂ 3 < δ`. (Dirichlet's theorem gives a two-sided approximation; if it is from
the wrong side, a suitable multiple of it, shifted by one, is from the right side.) -/
theorem exists_approx (δ : ℝ) (hδ : 0 < δ) :
    ∃ a K : ℕ, 0 < (a:ℝ) - K * θ ∧ (a:ℝ) - K * θ < δ := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  obtain ⟨j, k, hk0, -, hjk⟩ := Real.exists_int_int_abs_mul_sub_le θ (n := n + 1) (by omega)
  set b : ℝ := 1 / (((n + 1 : ℕ) : ℝ) + 1) with hb
  have hbpos : 0 < b := by positivity
  have hb2 : b ≤ 1 / 2 := by
    rw [hb]; apply one_div_le_one_div_of_le (by norm_num); push_cast; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
  have hbd : b < δ := by
    refine lt_of_le_of_lt ?_ hn
    rw [hb]; apply one_div_le_one_div_of_le (by positivity); push_cast; linarith
  have hk' : (0:ℤ) ≤ k := le_of_lt hk0
  have hk1 : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk0
  have hθ := one_lt_theta
  have hkθ : θ ≤ (k:ℝ) * θ := by nlinarith
  have habs := abs_le.mp hjk
  have hj : (1:ℤ) ≤ j := by
    by_contra hc
    push_neg at hc
    have : (j:ℝ) ≤ 0 := by exact_mod_cast (show j ≤ 0 by omega)
    linarith [habs.2]
  set kn := k.toNat with hkn
  set jn := j.toNat with hjn
  have hkc : (kn:ℝ) = (k:ℝ) := by rw [hkn, ← Int.cast_natCast, Int.toNat_of_nonneg hk']
  have hjc : (jn:ℝ) = (j:ℝ) := by rw [hjn, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  have hkn1 : 1 ≤ kn := by omega
  set η : ℝ := (kn:ℝ) * θ - jn with hη
  have hηb : |η| ≤ b := by rw [hη, hkc, hjc]; exact hjk
  have hη0 : η ≠ 0 := by
    intro h0; apply theta_mul_ne kn jn hkn1; linarith
  rcases lt_or_gt_of_ne hη0 with hneg | hpos
  · refine ⟨jn, kn, by linarith, ?_⟩
    have := neg_abs_le η
    linarith
  · set x : ℝ := 1 / η with hx
    have hxpos : 0 < x := by positivity
    have hc1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      intro h0; have := Nat.le_ceil x; rw [h0] at this; simp at this; linarith)
    set m := ⌈x⌉₊ - 1 with hm
    have hmc : (m:ℝ) = (⌈x⌉₊ : ℝ) - 1 := by rw [hm, Nat.cast_sub hc1]; simp
    have hm1 : (m:ℝ) < x := by have := Nat.ceil_lt_add_one hxpos.le; linarith
    have hm2 : x ≤ (m:ℝ) + 1 := by have := Nat.le_ceil x; linarith
    have hmη : (m:ℝ) * η < 1 := by
      have := (lt_div_iff₀ hpos).mp (by rw [hx] at hm1; exact hm1); linarith
    have hmη2 : 1 ≤ ((m:ℝ) + 1) * η := by
      have h' : 1 / η ≤ (m:ℝ) + 1 := by rw [← hx]; exact hm2
      exact (div_le_iff₀ hpos).mp h'
    refine ⟨m * jn + 1, m * kn, ?_, ?_⟩
    · push_cast
      have : (m:ℝ) * jn + 1 - (m:ℝ) * kn * θ = 1 - m * η := by rw [hη]; ring
      rw [this]; linarith
    · push_cast
      have : (m:ℝ) * jn + 1 - (m:ℝ) * kn * θ = 1 - m * η := by rw [hη]; ring
      rw [this]
      have := le_abs_self η
      nlinarith

/-- **Good pairs.** For every `J` there are `a, K` with `3^K < 2^a` and
`2·3^J·(2^a - 3^K) < 3^K`. -/
theorem exists_good_pair (J : ℕ) :
    ∃ a K : ℕ, 3 ^ K < 2 ^ a ∧ 2 * 3 ^ J * (2 ^ a - 3 ^ K) < 3 ^ K := by
  set M : ℕ := 2 * 3 ^ J with hM
  clear_value M
  have hM1 : 1 ≤ M := by rw [hM]; have := Nat.one_le_pow J 3 (by norm_num); omega
  have hMr : (0:ℝ) < M := by exact_mod_cast hM1
  obtain ⟨a, K, h1, h2⟩ := exists_approx (1 / (M:ℝ)) (by positivity)
  have hsplit : (2:ℝ) ^ a = 2 ^ ((a:ℝ) - K * θ) * 3 ^ K := by
    rw [← two_rpow_theta_mul, ← Real.rpow_add two_pos, sub_add_cancel, Real.rpow_natCast]
  have hgt : 1 < (2:ℝ) ^ ((a:ℝ) - K * θ) := Real.one_lt_rpow (by norm_num) h1
  have hlt : (2:ℝ) ^ ((a:ℝ) - K * θ) < 2 ^ (1 / (M:ℝ)) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h2
  have hbern : (2:ℝ) ^ (1 / (M:ℝ)) ≤ 1 + 1 / M := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (show M ≠ 0 by omega)]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div_mul_cancel hMr.ne',
      Real.rpow_one]
    have := one_add_mul_le_pow (a := 1 / (M:ℝ)) (by
      have : (0:ℝ) ≤ 1 / M := by positivity
      linarith) M
    rw [mul_one_div_cancel hMr.ne'] at this
    linarith
  have h3pos : (0:ℝ) < 3 ^ K := by positivity
  have hA : (3:ℝ) ^ K < 2 ^ a := by rw [hsplit]; nlinarith
  have hB : (M:ℝ) * 2 ^ a < M * 3 ^ K + 3 ^ K := by
    rw [hsplit]
    have h4 : 2 ^ ((a:ℝ) - K * θ) < 1 + 1 / (M:ℝ) := lt_of_lt_of_le hlt hbern
    have h5 : (M:ℝ) * 2 ^ ((a:ℝ) - K * θ) < M * (1 + 1 / M) := by
      exact mul_lt_mul_of_pos_left h4 hMr
    rw [mul_add, mul_one_div_cancel hMr.ne', mul_one] at h5
    nlinarith
  have hA' : 3 ^ K < 2 ^ a := by exact_mod_cast hA
  have hB' : M * 2 ^ a < M * 3 ^ K + 3 ^ K := by exact_mod_cast hB
  refine ⟨a, K, hA', ?_⟩
  have h3K : 0 < 3 ^ K := by positivity
  rw [Nat.mul_sub]
  omega

/-! ## The reduction: covering by staircase sums ⟹ infinitely many reachable `3^j` -/

/-- If every positive `2^a - 3^K` with `K ≥ 2` is a staircase sum (of any length), then
`Reach (3^j)` for infinitely many `j`. -/
theorem pow3_inf_of_inC_pairs
    (H : ∀ a K : ℕ, 2 ≤ K → 3 ^ K < 2 ^ a → InC (2 ^ a - 3 ^ K)) :
    ∀ N : ℕ, ∃ j, N ≤ j ∧ Reach (3 ^ j) := by
  intro N
  obtain ⟨a, K, hlt, hsm⟩ := exists_good_pair (N + 2)
  have hD : 0 < 2 ^ a - 3 ^ K := by omega
  have hNK : N + 2 < K := by
    have h1 : 3 ^ (N + 2) < 3 ^ K := by
      have : 3 ^ (N + 2) ≤ 2 * 3 ^ (N + 2) * (2 ^ a - 3 ^ K) := by
        have : 1 * 3 ^ (N + 2) ≤ (2 * (2 ^ a - 3 ^ K)) * 3 ^ (N + 2) :=
          Nat.mul_le_mul_right _ (by omega)
        calc 3 ^ (N + 2) = 1 * 3 ^ (N + 2) := by ring
          _ ≤ _ := this
          _ = _ := by ring
      omega
    exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 3)).mp h1
  obtain ⟨l, hp, hc⟩ := H a K (by omega) hlt
  have hlen := length_add_le (l := l) (J := N + 2) (K := K) (by omega) (by rw [hc]; exact hsm)
  refine ⟨K - l.length, by omega, ?_⟩
  exact reach_pow_three_of_inC (a := a) hp (by omega) (by omega)

/-- **Main reduction.** The length-free covering statement "every `D ≡ 5, 7 (mod 8)` with
`3 ∤ D` is a staircase sum" implies `Reach (3^j)` for infinitely many `j`. -/
theorem pow3_inf_of_cover
    (H : ∀ D : ℕ, (D % 8 = 5 ∨ D % 8 = 7) → D % 3 ≠ 0 → InC D) :
    ∀ N : ℕ, ∃ j, N ≤ j ∧ Reach (3 ^ j) := by
  apply pow3_inf_of_inC_pairs
  intro a K hK hlt
  apply H
  · have h9 : 9 ≤ 3 ^ K := by
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ K := Nat.pow_le_pow_right (by norm_num) hK
    have ha : 3 ≤ a := by
      by_contra hc; push_neg at hc
      have : 2 ^ a ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have h8 : 2 ^ a % 8 = 0 := by
      obtain ⟨c, rfl⟩ : ∃ c, a = c + 3 := ⟨a - 3, by omega⟩
      rw [pow_add]; simp
    rcases three_pow_mod_eight K with h | h <;> omega
  · have h3 : 3 ^ K % 3 = 0 := by
      obtain ⟨c, rfl⟩ : ∃ c, K = c + 1 := ⟨K - 1, by omega⟩
      rw [pow_succ]; simp
    have := two_pow_mod_three_ne_zero a
    omega

/-! ## Corollary for target (ii): Fermat-type numbers `2^m + 1` -/

/-- `Reach (3^j) → Reach (4^(j+1) + 1)` (the `(T,H,H)` chain; same statement as
`families.reach_four_pow_add_one`, reproved here so the file is self-contained). -/
theorem reach_four_pow_add_one' (j : ℕ) (h : Reach (3 ^ j)) : Reach (4 ^ (j + 1) + 1) := by
  have h0 : Reach (3 ^ (j + 1) + 1) := by
    have hodd : 3 ^ j % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
    have := h.triple_of_odd hodd
    rwa [show 3 * 3 ^ j = 3 ^ (j + 1) by rw [pow_succ, mul_comm]] at this
  have key : ∀ i, i ≤ j + 1 → Reach (4 ^ i * 3 ^ (j + 1 - i) + 1) := by
    intro i
    induction i with
    | zero => intro _; simpa using h0
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      apply Reach.third (by positivity)
      have e : 3 * (4 ^ (i + 1) * 3 ^ (j + 1 - (i + 1)) + 1) + 1
          = 2 * (2 * (4 ^ i * 3 ^ (j + 1 - i) + 1)) := by
        have : j + 1 - i = (j + 1 - (i + 1)) + 1 := by omega
        rw [this, pow_succ, pow_succ]; ring
      rw [e]; exact Reach.double (Reach.double h1)
  simpa using key (j + 1) le_rfl

/-- Under the covering statement, `2^m + 1` is reachable for infinitely many `m`. -/
theorem fermat_inf_of_cover
    (H : ∀ D : ℕ, (D % 8 = 5 ∨ D % 8 = 7) → D % 3 ≠ 0 → InC D) :
    ∀ N : ℕ, ∃ m, N ≤ m ∧ Reach (2 ^ m + 1) := by
  intro N
  obtain ⟨j, hj, hr⟩ := pow3_inf_of_cover H N
  refine ⟨2 * (j + 1), by omega, ?_⟩
  have := reach_four_pow_add_one' j hr
  rwa [show (4:ℕ) ^ (j + 1) = 2 ^ (2 * (j + 1)) by rw [pow_mul]; norm_num] at this

end RelaxedCollatz.Pow3Inf

#print axioms RelaxedCollatz.Pow3Inf.exists_good_pair
#print axioms RelaxedCollatz.Pow3Inf.pow3_inf_of_inC_pairs
#print axioms RelaxedCollatz.Pow3Inf.pow3_inf_of_cover
#print axioms RelaxedCollatz.Pow3Inf.reach_pow_three_of_inC
#print axioms RelaxedCollatz.Pow3Inf.fermat_inf_of_cover
