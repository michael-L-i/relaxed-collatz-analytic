import Attempts.hole35.CellCentreLight

/-!
# Track `hole35`, scoped attack round 61 (A588): lifting the exponent for `2` modulo powers of `3`, and centre holes on cells

* `one_add_pow_expand` : `(1 + c)^m = 1 + m c + c² t`.
* `four_pow_three_pow` : `4^(3^v) = 1 + 3^(v+1) u` with `3 ∤ u`.
* `order_two`          : `3^(v+1) ∣ 2^d - 1 → 2 * 3^v ∣ d`  (the order of `2` modulo `3^(v+1)` is `2·3^v`; only this direction is needed).
* `cell_valuation`     : for a W₂ cell `(a, k)` with offset `q` and any decomposition `q + B_(v+1) = 2^L + 3^(v+1) r`, `r ≥ 1`: `L < a` and `2 * 3^v ≤ a - L`.
* `cell_centre_tiny`   : if moreover `2^L + 2 ≤ 3^(v+1)` and `q + 1 < 2^(L+2)` (the hypotheses of `centre_block`), then `q + 8 < 6 * a`.

* `cell_shell_small`   : the same with `2^L + 2 ≤ 3^(v+1+s)`: `q + 8 < 6 * 3^s * a`.

So a counterexample to W₂ whose offset is a centre hole has `q < 6a ≤ 12k`.  Nothing here concerns off-centre holes.
-/

namespace RelaxedCollatz.Hole35Light

theorem one_add_pow_expand (c m : ℕ) : ∃ t, (1 + c) ^ m = 1 + m * c + c ^ 2 * t := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨m + t + c * t, ?_⟩
    rw [pow_succ, ht]; ring

theorem four_pow_three_pow (v : ℕ) : ∃ u, u % 3 ≠ 0 ∧ 4 ^ (3 ^ v) = 1 + 3 ^ (v + 1) * u := by
  induction v with
  | zero => exact ⟨1, by decide, by norm_num⟩
  | succ v ih =>
    obtain ⟨u, hu, he⟩ := ih
    refine ⟨u + 3 * (3 ^ v * u ^ 2 + 3 ^ (2 * v) * u ^ 3), by omega, ?_⟩
    have e1 : 4 ^ (3 ^ (v + 1)) = (4 ^ (3 ^ v)) ^ 3 := by rw [← pow_mul, pow_succ]
    rw [e1, he]
    have e2 : (3 : ℕ) ^ (2 * v) = 3 ^ v * 3 ^ v := by rw [← pow_add]; congr 1; omega
    rw [e2]; ring

theorem two_pow_mod_three_parity (d : ℕ) : 2 ^ d % 3 = if d % 2 = 0 then 1 else 2 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split <;> split <;> omega

theorem three_dvd_of_mul {m u : ℕ} (hu : u % 3 ≠ 0) (h : (m * u) % 3 = 0) : m % 3 = 0 := by
  rw [Nat.mul_mod] at h
  have h1 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  have h2 : u % 3 = 1 ∨ u % 3 = 2 := by omega
  rcases h1 with h1 | h1 | h1
  · exact h1
  · rcases h2 with h2 | h2 <;> rw [h1, h2] at h <;> norm_num at h
  · rcases h2 with h2 | h2 <;> rw [h1, h2] at h <;> norm_num at h

/-- **The order of `2` modulo `3^(v+1)`.** -/
theorem order_two : ∀ (v d : ℕ), 3 ^ (v + 1) ∣ 2 ^ d - 1 → 2 * 3 ^ v ∣ d := by
  intro v
  induction v with
  | zero =>
    intro d h
    have hpos : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by norm_num)
    have h3 : (2 ^ d - 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd (by simpa using h)
    have hm := two_pow_mod_three_parity d
    have hd : d % 2 = 0 := by
      by_contra hcon
      rw [if_neg hcon] at hm
      omega
    simpa using Nat.dvd_of_mod_eq_zero hd
  | succ v ih =>
    intro d h
    have h' : 3 ^ (v + 1) ∣ 2 ^ d - 1 := Nat.dvd_trans (pow_dvd_pow 3 (Nat.le_succ _)) h
    obtain ⟨m, rfl⟩ := ih d h'
    obtain ⟨u, hu, he⟩ := four_pow_three_pow v
    obtain ⟨t, ht⟩ := one_add_pow_expand (3 ^ (v + 1) * u) m
    have e1 : 2 ^ (2 * 3 ^ v * m) = (4 ^ (3 ^ v)) ^ m := by
      calc 2 ^ (2 * 3 ^ v * m) = 2 ^ (2 * (3 ^ v * m)) := by congr 1; ring
        _ = (2 ^ 2) ^ (3 ^ v * m) := pow_mul 2 2 _
        _ = 4 ^ (3 ^ v * m) := by norm_num
        _ = (4 ^ (3 ^ v)) ^ m := pow_mul 4 _ _
    have e2 : 2 ^ (2 * 3 ^ v * m) - 1 = 3 ^ (v + 1) * (m * u + 3 * (3 ^ v * (u ^ 2 * t))) := by
      rw [e1, he, ht]
      have : 1 + m * (3 ^ (v + 1) * u) + (3 ^ (v + 1) * u) ^ 2 * t
          = 1 + 3 ^ (v + 1) * (m * u + 3 * (3 ^ v * (u ^ 2 * t))) := by ring
      rw [this, Nat.add_sub_cancel_left]
    rw [e2] at h
    have e3 : 3 ^ (v + 1 + 1) = 3 ^ (v + 1) * 3 := pow_succ 3 (v + 1)
    rw [e3] at h
    have h3 : 3 ∣ m * u + 3 * (3 ^ v * (u ^ 2 * t)) :=
      Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero (by positivity)) h
    have h4 : (m * u) % 3 = 0 := by
      have := Nat.mod_eq_zero_of_dvd h3
      omega
    have h5 : m % 3 = 0 := three_dvd_of_mul hu h4
    obtain ⟨m', rfl⟩ := Nat.dvd_of_mod_eq_zero h5
    exact ⟨m', by rw [pow_succ]; ring⟩

/-- **Valuation bound for cells (lifting the exponent).** -/
theorem cell_valuation {a k L v r : ℕ} (hR : Bq k < 2 ^ a % 3 ^ k)
    (hq : (2 ^ a % 3 ^ k - Bq k) + Bq (v + 1) = 2 ^ L + 3 ^ (v + 1) * r) (hr : 1 ≤ r) :
    L < a ∧ 2 * 3 ^ v ≤ a - L := by
  obtain ⟨hcell, hN⟩ := cell_eq hR
  generalize 2 ^ (a + 1) / 3 ^ k = N at hcell hN
  have hBV := two_Bq (v + 1)
  have hBk := two_Bq k
  have hlt : 2 ^ a % 3 ^ k < 3 ^ k := Nat.mod_lt _ (Nat.pos_of_ne_zero (by positivity))
  have e1 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
  have hmul : 3 ^ (v + 1) * (2 * r - 1) = 2 * (3 ^ (v + 1) * r) - 3 ^ (v + 1) := by
    rw [Nat.mul_sub, Nat.mul_one]; congr 1; ring
  have hrpos : 3 ^ (v + 1) ≤ 3 ^ (v + 1) * r := Nat.le_mul_of_pos_right _ (by omega)
  have hZ : 2 * (2 ^ a % 3 ^ k - Bq k) - 1 = 2 ^ (L + 1) + 3 ^ (v + 1) * (2 * r - 1) := by
    rw [hmul]; omega
  have hVk : v + 1 ≤ k := by
    by_contra hcon
    push_neg at hcon
    have : 3 ^ k < 3 ^ (v + 1) := Nat.pow_lt_pow_right (by norm_num) hcon
    omega
  have hNpos : 0 < 3 ^ k * N := Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) (by omega)
  have hLa : L < a := by
    by_contra hcon
    push_neg at hcon
    have h1 : 2 ^ (a + 1) ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine ⟨hLa, ?_⟩
  -- 3^(v+1) divides 2^(a+1) - 2^(L+1) = 2^(L+1) (2^(a-L) - 1)
  have hk : 3 ^ k = 3 ^ (v + 1) * 3 ^ (k - (v + 1)) := by rw [← pow_add]; congr 1; omega
  have hsplit : 2 ^ (a + 1) = 2 ^ (L + 1) * 2 ^ (a - L) := by rw [← pow_add]; congr 1; omega
  have hone : 1 ≤ 2 ^ (a - L) := Nat.one_le_pow _ _ (by norm_num)
  have hdvd : 3 ^ (v + 1) ∣ 2 ^ (L + 1) * (2 ^ (a - L) - 1) := by
    refine ⟨(2 * r - 1) + 3 ^ (k - (v + 1)) * N, ?_⟩
    have e : 2 ^ (L + 1) * (2 ^ (a - L) - 1) = 2 ^ (L + 1) * 2 ^ (a - L) - 2 ^ (L + 1) := by
      rw [Nat.mul_sub, Nat.mul_one]
    have key : 2 ^ (L + 1) * 2 ^ (a - L) = 2 ^ (L + 1) + 3 ^ (v + 1) * ((2 * r - 1) + 3 ^ (k - (v + 1)) * N) := by
      rw [← hsplit, hcell, hZ, hk]; ring
    rw [e, key, Nat.add_sub_cancel_left]
  have hcop : Nat.Coprime (3 ^ (v + 1)) (2 ^ (L + 1)) := Nat.Coprime.pow _ _ (by decide)
  have hd := order_two v (a - L) (hcop.dvd_of_dvd_mul_left hdvd)
  exact Nat.le_of_dvd (by omega) hd

/-- **A centre hole that is the offset of a cell is tiny.** -/
theorem cell_centre_tiny {a k L v r : ℕ} (hR : Bq k < 2 ^ a % 3 ^ k)
    (hq : (2 ^ a % 3 ^ k - Bq k) + Bq (v + 1) = 2 ^ L + 3 ^ (v + 1) * r) (hr : 1 ≤ r)
    (hc : 2 ^ L + 2 ≤ 3 ^ (v + 1)) (hblock : (2 ^ a % 3 ^ k - Bq k) + 1 < 2 ^ (L + 2)) :
    (2 ^ a % 3 ^ k - Bq k) + 8 < 6 * a := by
  obtain ⟨hLa, hv⟩ := cell_valuation hR hq hr
  have e1 : 3 ^ (v + 1) = 3 * 3 ^ v := by rw [pow_succ]; ring
  have e2 : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [pow_add]; ring
  omega

/-- **Cells in a shell of index `s` have small offsets.**  For ANY decomposition of the offset with `2^L + 2 ≤ 3^(v+1+s)` and the block
condition `q + 1 < 2^(L+2)`: `q + 8 < 6 * 3^s * a`.  (`s = 0` is `cell_centre_tiny`; no hypothesis that `q` is a hole.) -/
theorem cell_shell_small {a k L v r s : ℕ} (hR : Bq k < 2 ^ a % 3 ^ k)
    (hq : (2 ^ a % 3 ^ k - Bq k) + Bq (v + 1) = 2 ^ L + 3 ^ (v + 1) * r) (hr : 1 ≤ r)
    (hc : 2 ^ L + 2 ≤ 3 ^ (v + 1 + s)) (hblock : (2 ^ a % 3 ^ k - Bq k) + 1 < 2 ^ (L + 2)) :
    (2 ^ a % 3 ^ k - Bq k) + 8 < 6 * 3 ^ s * a := by
  obtain ⟨hLa, hv⟩ := cell_valuation hR hq hr
  have e1 : 3 ^ (v + 1 + s) = 3 * (3 ^ s * 3 ^ v) := by rw [pow_add, pow_succ]; ring
  have e2 : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [pow_add]; ring
  have hs : 1 ≤ 3 ^ s := Nat.one_le_pow _ _ (by norm_num)
  -- 2 * (3^s * 3^v) ≤ 3^s * (a - L) ≤ 3^s * a
  have h1 : 3 ^ s * (2 * 3 ^ v) ≤ 3 ^ s * (a - L) := Nat.mul_le_mul_left _ hv
  have h2 : 3 ^ s * (a - L) ≤ 3 ^ s * a := Nat.mul_le_mul_left _ (Nat.sub_le a L)
  have h3 : 3 ^ s * (2 * 3 ^ v) = 2 * (3 ^ s * 3 ^ v) := by ring
  have h4 : 6 * 3 ^ s * a = 6 * (3 ^ s * a) := by ring
  rw [h4]
  omega

/-- The offsets left out by the shell index (`q = 2^L - 1`, where `2q - 1 - 2^(L+1) = -3`) are members: one row. -/
theorem inA_mersenne {L c : ℕ} (h : L ≤ c) : InA c (2 ^ L - 1) :=
  ⟨[L], List.pairwise_singleton _ _, fun x hx => by simp at hx; omega, by simp [mOf]⟩

/-- For a cell with offset `2^L - 1` the row fits under the cap `a`: `L ≤ a`. -/
theorem cell_mersenne_member {a k L : ℕ} (hR : Bq k < 2 ^ a % 3 ^ k) (hq : 2 ^ a % 3 ^ k - Bq k = 2 ^ L - 1) :
    InA a (2 ^ a % 3 ^ k - Bq k) := by
  rw [hq]
  apply inA_mersenne
  by_contra hcon
  push_neg at hcon
  have h1 : 2 ^ (a + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hcon
  have h2 : 2 ^ a % 3 ^ k ≤ 2 ^ a := Nat.mod_le _ _
  have h3 : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; ring
  have h4 : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by norm_num)
  have hB : 1 ≤ Bq k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      simp [Bq, Nat.mod_one] at hR
    · have h5 := two_Bq k
      have h6 : 3 ^ 1 ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) h0
      omega
  omega

/-- Controls.  `3^2 ∣ 2^6 - 1` and `2 * 3 ∣ 6`; the cell `(14, 9)`, offset `6543 = 2^2 + 3^2 * 727 - B_2`: `2 * 3 ≤ 14 - 2`. -/
example : 2 * 3 ^ 1 ∣ 6 := order_two 1 6 (by norm_num)
example : 2 < 14 ∧ 2 * 3 ^ 1 ≤ 14 - 2 :=
  cell_valuation (a := 14) (k := 9) (L := 2) (v := 1) (r := 727) (by decide) (by decide) (by norm_num)

#print axioms order_two
#print axioms cell_valuation
#print axioms cell_centre_tiny
#print axioms cell_shell_small
#print axioms cell_mersenne_member

end RelaxedCollatz.Hole35Light
