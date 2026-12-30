import Attempts.hole35.GameLight
import Mathlib.Data.Nat.GCD.Basic

/-!
# Track `hole35`, scoped attack round 56 (A583): W₂ in column-game coordinates, and the diagonal step

`G n W` (file `GameLight`) is the column game on `W = Z + 1`.  For a W₂ cell `(a, k)` with `R = 2^a % 3^k > B_k` the position is
`Z = 2R - 3^k = 2^(a+1) % 3^k`, an odd residue.

* `two_pow_succ_mod`  : `2^(a+1) % m` is `2r` or `2r - m`, `r = 2^a % m`.
* `cell_position`     : `B_k < R` ⟹ `2^(a+1) % 3^k + 1 = 2 (R - B_k)`.
* `G_iff_stable`      : for `q < B_(k+1)`: `G k (2q) ↔ ∃ c, InA c q`.
* `w2light_iff_game`  : `W2Light ↔` every cell with `B_k < R` wins the column game from `2^(a+1) % 3^k + 1` with cap `k`.
* `diag_residue`, `diag_N` : if `2^b % 3^(k+1) = 3^k + 2^s u` (`u < 3^k`, `s ≤ b`) then `u = 2^(b-s) % 3^k`, and the quotients satisfy
  `2^s N' = 3 N + 1`.
* `G_cap`             : a winning position below `3^(n'+1) - 1` wins with cap `n'`.
* `diag_win_one`, `diag_win_two` : the child wins ⟹ the parent wins, for `s = 1` and `s = 2`.

These are the forward steps of the game on `x = ⌊2^a/3^k⌋` written on residues; they restate W₂ and do not prove it.
-/

namespace RelaxedCollatz.Hole35Light

theorem two_pow_succ_mod (a m : ℕ) (hm : 0 < m) :
    2 ^ (a + 1) % m = if m ≤ 2 * (2 ^ a % m) then 2 * (2 ^ a % m) - m else 2 * (2 ^ a % m) := by
  have hr : 2 ^ a % m < m := Nat.mod_lt _ hm
  have e : 2 ^ (a + 1) = 2 * (2 ^ a % m) + m * (2 * (2 ^ a / m)) := by
    have := Nat.div_add_mod (2 ^ a) m
    rw [pow_succ]
    calc 2 ^ a * 2 = (m * (2 ^ a / m) + 2 ^ a % m) * 2 := by rw [this]
      _ = 2 * (2 ^ a % m) + m * (2 * (2 ^ a / m)) := by ring
  rw [e, Nat.add_mul_mod_self_left]
  split
  · rename_i h
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
  · rename_i h
    exact Nat.mod_eq_of_lt (by omega)

theorem cell_position {a k : ℕ} (hR : Bq k < 2 ^ a % 3 ^ k) :
    2 ^ (a + 1) % 3 ^ k + 1 = 2 * (2 ^ a % 3 ^ k - Bq k) := by
  have hB := two_Bq k
  rw [two_pow_succ_mod a (3 ^ k) (Nat.pos_of_ne_zero (by positivity)), if_pos (by omega)]
  omega

theorem exists_cap (l : List ℕ) : ∃ c, ∀ x ∈ l, x ≤ c := by
  induction l with
  | nil => exact ⟨0, fun x hx => by simp at hx⟩
  | cons h t ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨max h c, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (hc x hx') (Nat.le_max_right _ _)

theorem G_iff_stable {k q : ℕ} (hq : q < Bq (k + 1)) : G k (2 * q) ↔ ∃ c, InA c q := by
  rw [G_iff_RA]
  constructor
  · rintro ⟨l, _, hp, hm⟩
    obtain ⟨c, hc⟩ := exists_cap l
    exact ⟨c, l, hp, hc, hm⟩
  · rintro ⟨c, hA⟩
    obtain ⟨l, hlen, hp, _, hm⟩ := truncate hA hq
    exact ⟨l, by omega, hp, hm⟩

/-- **W₂ in column-game coordinates.** -/
theorem w2light_iff_game :
    W2Light ↔ ∀ k a : ℕ, 9 ≤ k → a ≤ 2 * k → Bq k < 2 ^ a % 3 ^ k → G k (2 ^ (a + 1) % 3 ^ k + 1) := by
  rw [w2light_iff_not_hole]
  have key : ∀ k a : ℕ, Bq k < 2 ^ a % 3 ^ k →
      (G k (2 ^ (a + 1) % 3 ^ k + 1) ↔ ∃ c, InA c (2 ^ a % 3 ^ k - Bq k)) := by
    intro k a hR
    rw [cell_position hR]
    apply G_iff_stable
    have hB := two_Bq k
    have hlt : 2 ^ a % 3 ^ k < 3 ^ k := Nat.mod_lt _ (Nat.pos_of_ne_zero (by positivity))
    have hs := Bq_succ k
    omega
  constructor
  · intro h k a hk ha hR
    exact (key k a hR).mpr (h k a hk ha (Nat.le_of_lt hR))
  · intro h k a hk ha hR
    rcases Nat.lt_or_ge (Bq k) (2 ^ a % 3 ^ k) with hlt | hge
    · exact (key k a hlt).mp (h k a hk ha hlt)
    · have e : 2 ^ a % 3 ^ k - Bq k = 0 := by omega
      rw [e]
      exact ⟨0, [], List.Pairwise.nil, fun x hx => by simp at hx, rfl⟩

/-- **Diagonal step, residues.** -/
theorem diag_residue {b k s u : ℕ} (hs : s ≤ b) (hu : u < 3 ^ k) (hZ : 2 ^ b % 3 ^ (k + 1) = 3 ^ k + 2 ^ s * u) :
    2 ^ (b - s) % 3 ^ k = u := by
  have hdm := Nat.div_add_mod (2 ^ b) (3 ^ (k + 1))
  rw [hZ] at hdm
  have hb : 2 ^ b = 2 ^ s * 2 ^ (b - s) := by rw [← pow_add]; congr 1; omega
  have h3 : 3 ^ (k + 1) = 3 ^ k * 3 := pow_succ 3 k
  -- 2^s * 2^(b-s) = 2^s * u + 3^k * (3 * d + 1)
  have hle : u ≤ 2 ^ (b - s) := by
    by_contra hcon
    push_neg at hcon
    have h1 : 2 ^ s * 2 ^ (b - s) < 2 ^ s * u := Nat.mul_lt_mul_of_pos_left hcon (Nat.pos_of_ne_zero (by positivity))
    have h2 : 0 < 3 ^ k := Nat.pos_of_ne_zero (by positivity)
    have h4 : 0 ≤ 3 ^ (k + 1) * (2 ^ b / 3 ^ (k + 1)) := Nat.zero_le _
    omega
  have hdvd : 3 ^ k ∣ 2 ^ s * (2 ^ (b - s) - u) := by
    refine ⟨3 * (2 ^ b / 3 ^ (k + 1)) + 1, ?_⟩
    have e1 : 2 ^ s * (2 ^ (b - s) - u) = 2 ^ s * 2 ^ (b - s) - 2 ^ s * u := Nat.mul_sub _ _ _
    have key : 2 ^ s * 2 ^ (b - s) = 2 ^ s * u + 3 ^ k * (3 * (2 ^ b / 3 ^ (k + 1)) + 1) := by
      rw [← hb]
      calc 2 ^ b = 3 ^ (k + 1) * (2 ^ b / 3 ^ (k + 1)) + (3 ^ k + 2 ^ s * u) := hdm.symm
        _ = 2 ^ s * u + 3 ^ k * (3 * (2 ^ b / 3 ^ (k + 1)) + 1) := by rw [h3]; ring
    rw [e1, key, Nat.add_sub_cancel_left]
  have hcop : Nat.Coprime (3 ^ k) (2 ^ s) := Nat.Coprime.pow _ _ (by decide)
  obtain ⟨M, hM⟩ := hcop.dvd_of_dvd_mul_left hdvd
  have e3 : 2 ^ (b - s) = u + 3 ^ k * M := by omega
  rw [e3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]

/-- **Diagonal step, quotients:** `N' = (3N+1)/2^s`. -/
theorem diag_N {b k s u N N' : ℕ} (hs : s ≤ b) (h1 : 2 ^ b = 3 ^ k + 2 ^ s * u + 3 ^ (k + 1) * N)
    (h2 : 2 ^ (b - s) = u + 3 ^ k * N') : 2 ^ s * N' = 3 * N + 1 := by
  have hb : 2 ^ b = 2 ^ s * 2 ^ (b - s) := by rw [← pow_add]; congr 1; omega
  rw [hb, h2, pow_succ] at h1
  have h3 : 3 ^ k * (2 ^ s * N') = 3 ^ k * (3 * N + 1) := by
    have : 2 ^ s * (u + 3 ^ k * N') = 2 ^ s * u + 3 ^ k * (2 ^ s * N') := by ring
    have e : 3 ^ k + 2 ^ s * u + 3 ^ k * 3 * N = 2 ^ s * u + 3 ^ k * (3 * N + 1) := by ring
    rw [this, e] at h1
    exact Nat.add_left_cancel h1
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (by positivity)) h3

/-- A winning position below `3^(n'+1) - 1` wins with cap `n'`. -/
theorem G_cap {n n' W : ℕ} (h : G n W) (hW : W + 1 < 3 ^ (n' + 1)) : G n' W := by
  cases h with
  | win => exact G.win n'
  | @move _ k _ W' hk1 _ he hg =>
    refine G.move hk1 ?_ he hg
    by_contra hcon
    push_neg at hcon
    have : 3 ^ (n' + 1) ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hcon
    omega

/-- **`s = 1`:** `Z = 3^k + 2u`; the child `u` (position `W' = u + 1`) wins with cap `k` ⟹ `Z` wins with cap `k + 1`. -/
theorem diag_win_one {k W' : ℕ} (hk : 1 ≤ k) (h : G k W') : G (k + 1) (3 ^ k + 2 * W' - 1) := by
  have hp : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
  exact G.move hk (Nat.le_succ k) (by omega) h

/-- **`s = 2`:** `Z = 3^(j+1) + 4u`; the child `u` wins with cap `j + 1` and `u + 2 < 3^(j+1)` ⟹ `Z` wins with cap `j + 2`
(rows `j, j`). -/
theorem diag_win_two {j W' : ℕ} (hj : 1 ≤ j) (h : G (j + 1) W') (hsz : W' + 1 < 3 ^ (j + 1)) :
    G (j + 2) (3 ^ (j + 1) + 4 * W' - 3) := by
  have hc : G j W' := G_cap h hsz
  have hp : 3 ≤ 3 ^ j := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  have h3 : 3 ^ (j + 1) = 3 ^ j * 3 := pow_succ 3 j
  have h1 : G j (3 ^ j + 2 * W' - 1) := G.move hj (Nat.le_refl j) (by omega) hc
  exact G.move hj (by omega) (by omega) h1

/-- Controls.  `(a, k) = (14, 9)`: `2^14 % 3^9 = 16384 > B_9 = 9841`, position `2^15 % 3^9 + 1 = 13086 = 2 * 6543`.
Diagonal: `2^15 % 3^9 = 13085 = 3^8 + 2^2 * 1631` and `2^13 % 3^8 = 1631`. -/
example : 2 ^ (14 + 1) % 3 ^ 9 + 1 = 2 * (2 ^ 14 % 3 ^ 9 - Bq 9) := cell_position (by decide)
example : 2 ^ (15 - 2) % 3 ^ 8 = 1631 := diag_residue (b := 15) (k := 8) (s := 2) (by norm_num) (by norm_num) (by norm_num)

#print axioms w2light_iff_game
#print axioms diag_residue
#print axioms diag_N
#print axioms diag_win_one
#print axioms diag_win_two

end RelaxedCollatz.Hole35Light
