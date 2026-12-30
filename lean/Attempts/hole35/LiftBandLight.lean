import Attempts.hole35.TwoUnitLight
import Attempts.hole35.BudgetLight

/-!
# Track `hole35`, round 415 (ledger A939): the small band is hole-free modulo Lift Absorption (LA)

Paper: notes §1917–§1920.  Every thin hole is a parity-matched lift `δ = 2t + B_k` of a hole `t` (A937).  The column
`k − 2` alternative of the RB grammar is the identity `2t + B_k = 2(t + 2·3^(k−2)) + B_(k−2)`, and
`t < 2·3^(k−2)  ⟺  2δ + 1 < 17·3^(k−2)` (band `β = (2δ−1)/3^(k+1) < 17/27`, exact).

* `LA` (hypothesis, census: 0 failures against base rate 4.54): a hole `t < 2·3^(k−2)`, `t ≡ k (mod 2)`, has
  `t + 2·3^(k−2)` with `≤ k − 2` rows.
* `small_band_member` : under `LA`, every `δ = 2t + B_k` with `t < 2·3^(k−2)`, `t ≡ k` is a member — no thin hole in the
  band `β < 17/27`.
* `partner_band_member` : under `LA`, `δ = 2t + B_k`, `t = 2s + B_k`, `s ≡ k (mod 2)`, `s < 2·3^(k−2)` is a member
  (the `s ≡ k` half of the partner band `β ∈ [1, 43/27)`).
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem lift_k2_identity (t k : Nat) (hk : 3 ≤ k) :
    2 * t + Bq k = 2 * (t + 2 * 3 ^ (k - 2)) + Bq (k - 2) := by
  have h1 := two_Bq (k - 2)
  have hBk : Bq k = 9 * Bq (k - 2) + 4 := by
    rw [show k = (k - 2) + 1 + 1 by omega]
    show 3 * (3 * Bq (k - 2) + 1) + 1 = 9 * Bq (k - 2) + 4
    ring
  omega

theorem lift_band_iff {δ t k : Nat} (hk : 3 ≤ k) (he : δ = 2 * t + Bq k) :
    t < 2 * 3 ^ (k - 2) ↔ 2 * δ + 1 < 17 * 3 ^ (k - 2) := by
  have h := two_Bq k
  have e : 3 ^ k = 9 * 3 ^ (k - 2) := by
    rw [show k = (k - 2) + 2 by omega, Nat.pow_add]; norm_num; ring
  rw [e] at h
  omega

/-- Lift Absorption (open; the hole-free-slice input). -/
def LA : Prop :=
  ∀ t k : Nat, 3 ≤ k → t % 2 = k % 2 → t < 2 * 3 ^ (k - 2) → (∀ c, ¬ InA c t) → RB (t + 2 * 3 ^ (k - 2)) (k - 2)

/-- A member below `B_k` has an RB representation with at most `k` rows. -/
theorem member_RB_of_lt {t k : Nat} (hA : ∃ c, InA c t) (hlt : t < Bq k) : RB t k := by
  obtain ⟨r, hr⟩ := (member_iff_RB t).1 hA
  obtain ⟨a, c, hap, ha1, hac, -, hmo⟩ := RB_sound hr
  have hB := Bq_le_mOf a ha1
  rw [hmo] at hB
  have hlen : a.length ≤ k := by
    by_contra hcon
    have := Bq_mono (show k ≤ a.length by omega)
    omega
  have := RB_complete c a hap ha1 hac k hlen
  rwa [hmo] at this

theorem small_band_member (hLA : LA) {t k : Nat} (hk : 3 ≤ k) (hpar : t % 2 = k % 2)
    (hsmall : t < 2 * 3 ^ (k - 2)) : ∃ c, InA c (2 * t + Bq k) := by
  rw [member_iff_RB]
  by_cases hA : ∃ c, InA c t
  · have hlt : t < Bq k := by
      have h := two_Bq k
      have e : 3 ^ k = 9 * 3 ^ (k - 2) := by
        rw [show k = (k - 2) + 2 by omega, Nat.pow_add]; norm_num; ring
      omega
    exact ⟨k, RB.step (by omega) le_rfl rfl (member_RB_of_lt hA hlt)⟩
  · push_neg at hA
    exact ⟨k - 2, RB.step (by omega) le_rfl (lift_k2_identity t k hk) (hLA t k hk hpar hsmall hA)⟩

theorem partner_band_member (hLA : LA) {s k : Nat} (hk : 3 ≤ k) (hpar : s % 2 = k % 2)
    (hsmall : s < 2 * 3 ^ (k - 2)) : ∃ c, InA c (2 * (2 * s + Bq k) + Bq k) := by
  have hA := small_band_member hLA hk hpar hsmall
  rw [member_iff_RB]
  -- `2s + B_k` is a member; it lies below `B_(k+1)`, so it has `≤ k + 1` rows; use the column `k` step
  have hlt : 2 * s + Bq k < Bq (k + 1) := by
    have h := two_Bq k
    have h1 := two_Bq (k + 1)
    have e : 3 ^ k = 9 * 3 ^ (k - 2) := by
      rw [show k = (k - 2) + 2 by omega, Nat.pow_add]; norm_num; ring
    have e1 : 3 ^ (k + 1) = 27 * 3 ^ (k - 2) := by
      rw [show k + 1 = (k - 2) + 3 by omega, Nat.pow_add]; norm_num; ring
    omega
  have hRB := member_RB_of_lt hA hlt
  -- rows ≤ k: the leading column of `2s + B_k` cannot be `k + 1` (`B_(k+1) > 2s + B_k`)
  generalize 2 * s + Bq k = x at hRB hlt ⊢
  cases hRB with
  | zero => exact ⟨k, RB.step (by omega) le_rfl rfl (RB.zero k)⟩
  | @step _ y j _ hj hjr hx hy =>
    have hjk : j ≤ k := by
      by_contra hcon
      have := Bq_mono (show k + 1 ≤ j by omega)
      omega
    exact ⟨k, RB.step (by omega) le_rfl rfl (RB.step hj hjk hx hy)⟩

#print axioms lift_k2_identity
#print axioms lift_band_iff
#print axioms small_band_member
#print axioms partner_band_member

end RelaxedCollatz.Hole35Light
