import Attempts.hole35.TowerFormLight

/-!
# Track `hole35`, round 380 (ledger A904): even-numerator escape from `(−2, 0)`, kernel-checked

Paper: notes §1778.  `Esc N w`: the negative rational `x = −N/3^w` has a relaxed walk (tripling `x ↦ 3x + 1` kept negative,
halving at even numerator) reaching `x ≥ −1/3` at a level `w ≥ 1` (after which one tripling gives a value `≥ 0`): the A899
escape.  In the coordinate `x = −2 + U/3^w` the word `hT` is `(U, w) ↦ (U/2, w − 1)` (expansion `3/2` away from the
repelling point `−2`), and `h²` followed by triplings climbs away from the tripling fixed point `−1/2`.

* `esc_T_run`: `4M + U = 2·3^w`, `U ≥ 2` ⟹ `Esc M w` (triplings from just above `−1/2`).
* `esc_val1`: `U ≡ 2 (mod 4)` ⟹ `Esc N w` (`h²`, then `esc_T_run`).
* `esc_even_window`: every `x = −N/3^w ∈ (−2, 0]` with even `N` escapes (`w ≥ 1`); `hT` while `4 ∣ U`.
* `tower_sub_one_escapes`: for odd `q < 3^j` the endpoint class `−(q + 3^j)/3^j` of the trap value `λ = q/3^j < 1`
  escapes; so **no `λ < 1` is an all-walk level-1 trap** (case (iii) of the tower classification).
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

/-- Escape exists from the state `(N, w)`, i.e. from `x = −N/3^w`. -/
inductive Esc : Nat → Nat → Prop
  | stop {N w : Nat} : 1 ≤ w → N ≤ 3 ^ (w - 1) → Esc N w
  | tri {N w : Nat} : 1 ≤ w → 3 ^ (w - 1) < N → Esc (N - 3 ^ (w - 1)) (w - 1) → Esc N w
  | half {N w : Nat} : N % 2 = 0 → Esc (N / 2) w → Esc N w

/-- Triplings from just above the fixed point `−1/2`: `x = −1/2 + U/(4·3^w)` with `U ≥ 2` escapes. -/
theorem esc_T_run : ∀ w, 1 ≤ w → ∀ M U, 2 ≤ U → 4 * M + U = 2 * 3 ^ w → Esc M w := by
  intro w
  induction w with
  | zero => intro h; omega
  | succ w ih =>
    intro _ M U hU hM
    rcases Nat.eq_zero_or_pos w with h0 | hw
    · subst h0
      refine Esc.stop (by omega) ?_
      have : (3 : Nat) ^ (0 + 1) = 3 := by norm_num
      rw [this] at hM
      have : (3 : Nat) ^ (0 + 1 - 1) = 1 := by norm_num
      rw [this]; omega
    · by_cases hle : M ≤ 3 ^ w
      · exact Esc.stop (by omega) (by simpa using hle)
      · have hlt : 3 ^ (w + 1 - 1) < M := by simpa using (Nat.lt_of_not_le hle)
        refine Esc.tri (by omega) hlt ?_
        simp only [Nat.add_sub_cancel]
        refine ih hw (M - 3 ^ w) U hU ?_
        have e3 : 3 ^ (w + 1) = 3 * 3 ^ w := by rw [Nat.pow_succ]; ring
        rw [e3] at hM
        have hlt' := Nat.lt_of_not_le hle
        generalize 3 ^ w = P at hM hlt' ⊢
        omega

/-- Valuation one: `x = −2 + U/3^w` with `U ≡ 2 (mod 4)` escapes via `h²` and triplings. -/
theorem esc_val1 {N w U : Nat} (hw : 1 ≤ w) (hU : U % 4 = 2) (hN : N + U = 2 * 3 ^ w) : Esc N w := by
  have hodd : 3 ^ w % 2 = 1 := Nat.pow_mod 3 w 2 ▸ (by simp)
  have h4 : N % 4 = 0 := by
    generalize 3 ^ w = P at hodd hN
    omega
  refine Esc.half (by omega) (Esc.half (by omega) ?_)
  refine esc_T_run w hw (N / 2 / 2) U (by omega) ?_
  generalize 3 ^ w = P at hodd hN
  omega

/-- **Even-numerator escape**: every `x = −N/3^w` with `N + U = 2·3^w`, `U > 0` even (i.e. `x ∈ (−2, 0]`, `N` even),
`w ≥ 1`, escapes. -/
theorem esc_even_window : ∀ U, ∀ {N w : Nat}, 1 ≤ w → 0 < U → U % 2 = 0 → N + U = 2 * 3 ^ w → Esc N w := by
  intro U
  induction U using Nat.strong_induction_on with
  | _ U ih =>
    intro N w hw hU hev hN
    rcases (by omega : U % 4 = 2 ∨ U % 4 = 0) with h2 | h0
    · exact esc_val1 hw h2 hN
    · have hNe : N % 2 = 0 := by
        generalize 3 ^ w = P at hN
        omega
      refine Esc.half hNe ?_
      by_cases hle : N / 2 ≤ 3 ^ (w - 1)
      · exact Esc.stop hw hle
      · have hlt := Nat.lt_of_not_le hle
        refine Esc.tri hw hlt ?_
        have e3 : 3 ^ w = 3 * 3 ^ (w - 1) := by
          rw [← Nat.pow_succ']; congr 1; omega
        rw [e3] at hN
        have hw1 : 1 ≤ w - 1 := by
          by_contra hc
          have h1 : w - 1 = 0 := by omega
          rw [h1] at hlt hN
          simp at hlt hN
          omega
        refine ih (U / 2) (by omega) hw1 (by omega) (by omega) ?_
        generalize 3 ^ (w - 1) = P at hN hlt ⊢
        omega

/-- **Case (iii) of the tower classification**: for odd `q < 3^j` (`j ≥ 1`), the endpoint `(i, b') = (0, 1)` class
`−(q + 3^j)/3^j` of the trap value `λ = q/3^j` escapes. -/
theorem tower_sub_one_escapes {q j : Nat} (hj : 1 ≤ j) (hq : q % 2 = 1) (hlt : q < 3 ^ j) : Esc (q + 3 ^ j) j := by
  have hodd : 3 ^ j % 2 = 1 := Nat.pow_mod 3 j 2 ▸ (by simp)
  refine esc_even_window (3 ^ j - q) hj (by omega) ?_ ?_
  · generalize 3 ^ j = P at hodd hlt ⊢; omega
  · generalize 3 ^ j = P at hodd hlt ⊢; omega

/-- Control: `x = −10/9` escapes (`hTh`), and `λ = 5/9`: `Esc 14 2`. -/
example : Esc 10 2 := esc_even_window 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
example : Esc 14 2 := tower_sub_one_escapes (q := 5) (j := 2) (by norm_num) (by norm_num) (by norm_num)

#print axioms esc_T_run
#print axioms esc_even_window
#print axioms tower_sub_one_escapes

end RelaxedCollatz.Hole35Light
