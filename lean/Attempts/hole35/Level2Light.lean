import Attempts.hole35.TrapCLight

/-!
# Track `hole35`, round 374 (ledger A898): the level-2 trap, kernel-checked

Paper: notes §1757–§1759.  At a level-2 point (shell parameter `Z = 3^(−e)`), a trap route lands at an escape point
`Y ≡ −(Q_T + 3^f)` (mod a high power of 2), `f = i + v_T − e`.  By lifting the exponent, `3^f ≡ 1 (mod 2^(t+2))` when
`2^t ∣ f`, `t ≥ 1` (`three_pow_mod`), so `Y ≡ −(Q_T + 1) (mod 2^(t+2))`.  Hence every continuation from `Y` with at most
`t + 2` halvings ends `≥ Y / (Q_T + 1)` (`level2_trap`): the escape is trapped for `v₂(f) + 2` halvings, uniformly in `f`.

* `three_pow_two_pow_mod`, `three_pow_mod`, `level2_trap`.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

/-- `3^(2^t) ≡ 1 (mod 2^(t+2))` for `t ≥ 1` (lifting the exponent, the direction needed). -/
theorem three_pow_two_pow_mod : ∀ t : Nat, 1 ≤ t → 3 ^ (2 ^ t) % 2 ^ (t + 2) = 1 := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · subst h0; decide
    · have h := ih hpos
      have hd := Nat.div_add_mod (3 ^ (2 ^ t)) (2 ^ (t + 2))
      rw [h] at hd
      generalize hq : 3 ^ (2 ^ t) / 2 ^ (t + 2) = q at hd
      have e1 : 3 ^ (2 ^ (t + 1)) = (3 ^ (2 ^ t)) ^ 2 := by rw [Nat.pow_succ, Nat.pow_mul]
      rw [e1, ← hd]
      have e2 : (2 ^ (t + 2) * q + 1) ^ 2 = 2 ^ (t + 1 + 2) * (2 ^ (t + 1) * q ^ 2 + q) + 1 := by
        have : 2 ^ (t + 1 + 2) = 2 * 2 ^ (t + 2) := by rw [show t + 1 + 2 = (t + 2) + 1 by omega, Nat.pow_succ]; ring
        rw [this]
        have : 2 ^ (t + 2) = 2 * 2 ^ (t + 1) := by rw [show t + 2 = (t + 1) + 1 by omega, Nat.pow_succ]; ring
        rw [this]; ring
      rw [e2, Nat.mul_add_mod]
      have : 1 < 2 ^ (t + 1 + 2) := Nat.one_lt_two_pow (by omega)
      exact Nat.mod_eq_of_lt this

/-- `3^f ≡ 1 (mod 2^(t+2))` whenever `2^t ∣ f`, `t ≥ 1`. -/
theorem three_pow_mod {f t : Nat} (ht : 1 ≤ t) (hf : 2 ^ t ∣ f) : 3 ^ f % 2 ^ (t + 2) = 1 := by
  obtain ⟨u, rfl⟩ := hf
  rw [Nat.pow_mul, Nat.pow_mod, three_pow_two_pow_mod t ht, Nat.one_pow]
  exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))

/-- **Level-2 trap.**  If `2^t ∣ f` (`t ≥ 1`) and `Y ≡ −(Q_T + 3^f) (mod 2^(t+2))`, then every walk from `Y` with at most
`t + 2` halvings ends at `m ≥ Y / (Q_T + 1)`. -/
theorem level2_trap {Y m v H QT f t : Nat} (ht : 1 ≤ t) (hf : 2 ^ t ∣ f) (hY : 2 ^ (t + 2) ∣ Y + QT + 3 ^ f)
    (hH : H ≤ t + 2) (hs : Steps Y m v H) : Y ≤ (QT + 1) * m := by
  have hmod := three_pow_mod ht hf
  have h3 : 2 ^ (t + 2) ∣ 3 ^ f - 1 := by
    have hd := Nat.div_add_mod (3 ^ f) (2 ^ (t + 2))
    rw [hmod] at hd
    refine ⟨3 ^ f / 2 ^ (t + 2), ?_⟩
    generalize 2 ^ (t + 2) * (3 ^ f / 2 ^ (t + 2)) = W at hd ⊢
    omega
  have hsum : 2 ^ (t + 2) ∣ Y + (QT + 1) := by
    have := Nat.dvd_sub hY h3
    have e : Y + QT + 3 ^ f - (3 ^ f - 1) = Y + (QT + 1) := by
      have : 1 ≤ 3 ^ f := Nat.one_le_pow _ _ (by norm_num)
      omega
    rwa [e] at this
  have hH' : 2 ^ H ∣ Y + (QT + 1) := (Nat.pow_dvd_pow 2 hH).trans hsum
  exact neg_trap_value hs (by omega) hH'

/-- **Level-2 trap, general offset.**  If `2^t ∣ f` (`t ≥ 1`) and `Y ≡ −(Q + 3^δ·3^f) (mod 2^(t+2))`, every walk from `Y`
with at most `t + 2` halvings ends at `m ≥ Y / (Q + 3^δ)`.  (This is the bound used for every option in the round-373 cell
check, where the escape class is `−(Q_T + 3^δ)` with `δ = a − e`.) -/
theorem level2_trap_gen {Y m v H Q f t δ : Nat} (ht : 1 ≤ t) (hf : 2 ^ t ∣ f)
    (hY : 2 ^ (t + 2) ∣ Y + Q + 3 ^ δ * 3 ^ f) (hH : H ≤ t + 2) (hs : Steps Y m v H) :
    Y ≤ (Q + 3 ^ δ) * m := by
  have hmod := three_pow_mod ht hf
  have h3 : 2 ^ (t + 2) ∣ 3 ^ f - 1 := by
    have hd := Nat.div_add_mod (3 ^ f) (2 ^ (t + 2))
    rw [hmod] at hd
    refine ⟨3 ^ f / 2 ^ (t + 2), ?_⟩
    generalize 2 ^ (t + 2) * (3 ^ f / 2 ^ (t + 2)) = W at hd ⊢
    omega
  have h3' : 2 ^ (t + 2) ∣ 3 ^ δ * 3 ^ f - 3 ^ δ := by
    have : 3 ^ δ * 3 ^ f - 3 ^ δ = 3 ^ δ * (3 ^ f - 1) := by rw [Nat.mul_sub, Nat.mul_one]
    rw [this]; exact Dvd.dvd.mul_left h3 _
  have hsum : 2 ^ (t + 2) ∣ Y + (Q + 3 ^ δ) := by
    have := Nat.dvd_sub hY h3'
    have e : Y + Q + 3 ^ δ * 3 ^ f - (3 ^ δ * 3 ^ f - 3 ^ δ) = Y + (Q + 3 ^ δ) := by
      have h1 : 3 ^ δ ≤ 3 ^ δ * 3 ^ f := Nat.le_mul_of_pos_right _ (by positivity)
      generalize 3 ^ δ * 3 ^ f = P at h1 ⊢
      generalize 3 ^ δ = D at h1 ⊢
      omega
    rwa [e] at this
  have hH' : 2 ^ H ∣ Y + (Q + 3 ^ δ) := (Nat.pow_dvd_pow 2 hH).trans hsum
  have hQ : 1 ≤ Q + 3 ^ δ := by have : 1 ≤ 3 ^ δ := Nat.one_le_pow _ _ (by norm_num); omega
  exact neg_trap_value hs hQ hH'

#print axioms three_pow_two_pow_mod
#print axioms level2_trap
#print axioms level2_trap_gen

end RelaxedCollatz.Hole35Light
