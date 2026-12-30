import Attempts.hole35.LABranchLight
import Attempts.hole35.ParityLight

/-!
# Track `hole35`, round 418 (ledger A942): the hole-free C-R2 slice reduces to two pure hole-pair statements

Paper: notes §1929–§1932.  Row-parity (`rows_auto`, A824) removes every row-count condition in the same-parity regime:

* `NSP2` : no hole pair `(t, t + 2·3^n)` with `t ≡ n (mod 2)`, `t < 2·3^n`.   (census 0 vs base rate 4.54)
* `NSP1` : no hole pair `(s, s + 3^m)`   with `s ≡ m (mod 2)`, `s < B_m`.     (census 0 vs base rate 8.71)
  (opposite-parity controls: 1 vs 0.93 and 2 vs 0.57 — pairs occur at base rate there.)

* `LA_of_NSP2`  : `NSP2 ⟹ LA` (A939).
* `R_member`    : `NSP1` ⟹ `2(2s + B_k) + B_k ∈ A` for a hole `s ≢ k (mod 2)`, `s < B_(k−1)` (the residual R, band `β < 13/9`).
* `slice_members` : under `NSP1 ∧ NSP2`, every `2t + B_k` with `t < 2·3^(k−2)`, `t ≡ k`, and every
  `2(2s + B_k) + B_k` with `s < B_(k−1)` is a member — the C-R2 band `(1/3, 13/27)` (images `β ∈ (1/3, 13/27) ∪ (1, 13/9)`)
  contains no thin hole.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

def NSP2 : Prop :=
  ∀ t n : Nat, t % 2 = n % 2 → t < 2 * 3 ^ n → (∀ c, ¬ InA c t) → ∃ c, InA c (t + 2 * 3 ^ n)

def NSP1 : Prop :=
  ∀ s m : Nat, s % 2 = m % 2 → s < Bq m → (∀ c, ¬ InA c s) → ∃ c, InA c (s + 3 ^ m)

theorem RB_of_parity {x j : Nat} (hA : ∃ c, InA c x) (hx : x < Bq (j + 2)) (hp : x % 2 = j % 2) : RB x j := by
  obtain ⟨c, hc⟩ := hA
  obtain ⟨a, hap, ha1, hac, hlen, hmo⟩ := rows_auto hc hx hp
  have := RB_complete c a hap ha1 hac j hlen
  rwa [hmo] at this

theorem LA_of_NSP2 (h : NSP2) : LA := by
  intro t k hk hpar hsmall hole
  have hpar' : t % 2 = (k - 2) % 2 := by omega
  refine RB_of_parity (h t (k - 2) hpar' hsmall hole) ?_ (by omega)
  have hB := two_Bq (k - 2 + 2)
  have e : 3 ^ (k - 2 + 2) = 9 * 3 ^ (k - 2) := by rw [Nat.pow_add]; norm_num; ring
  rw [e] at hB
  omega

theorem R_member (h : NSP1) {s k : Nat} (hk : 3 ≤ k) (hpar : s % 2 ≠ k % 2) (hsmall : s < Bq (k - 1))
    (hole : ∀ c, ¬ InA c s) : ∃ c, InA c (2 * (2 * s + Bq k) + Bq k) := by
  have hpar' : s % 2 = (k - 1) % 2 := by omega
  have hx := h s (k - 1) hpar' hsmall hole
  have b1 := two_Bq (k - 1)
  have b2 := two_Bq (k - 2)
  have hBk : Bq k = 3 * Bq (k - 1) + 1 := by rw [show k = (k - 1) + 1 by omega]; rfl
  have hBk1 : Bq (k - 1) = 3 * Bq (k - 2) + 1 := by rw [show k - 1 = (k - 2) + 1 by omega]; rfl
  have hBpar := Bq_mod_four_parity (k - 1)
  have hRB : RB (s + 3 ^ (k - 1)) (k - 2) := by
    refine RB_of_parity hx (by rw [show k - 2 + 2 = k by omega]; omega) ?_
    have h3 : 3 ^ (k - 1) % 2 = 1 := Nat.pow_mod 3 (k - 1) 2 ▸ by simp
    omega
  rw [member_iff_RB]
  refine ⟨k - 2, RB.step (by omega) le_rfl ?_ (RB.step (by omega) le_rfl rfl hRB)⟩
  omega

theorem slice_members (h1 : NSP1) (h2 : NSP2) {k : Nat} (hk : 3 ≤ k) :
    (∀ t, t % 2 = k % 2 → t < 2 * 3 ^ (k - 2) → ∃ c, InA c (2 * t + Bq k)) ∧
    (∀ s, s < Bq (k - 1) → ∃ c, InA c (2 * (2 * s + Bq k) + Bq k)) := by
  have hLA := LA_of_NSP2 h2
  have hlt : ∀ s, s < Bq (k - 1) → s < 2 * 3 ^ (k - 2) := by
    intro s hs
    have b := two_Bq (k - 2)
    have hBk1 : Bq (k - 1) = 3 * Bq (k - 2) + 1 := by rw [show k - 1 = (k - 2) + 1 by omega]; rfl
    omega
  refine ⟨fun t hp hs => small_band_member hLA hk hp hs, fun s hs => ?_⟩
  by_cases hp : s % 2 = k % 2
  · exact partner_band_member hLA hk hp (hlt s hs)
  · by_cases hA : ∃ c, InA c s
    · -- `s` is a member below `B_(k−1)`: `2s + B_k` and then `δ` are members
      have hRs := member_RB_of_lt hA (lt_of_lt_of_le hs (Bq_mono (by omega : k - 1 ≤ k)))
      rw [member_iff_RB]
      exact ⟨k, RB.step (by omega) le_rfl rfl (RB.step (by omega) le_rfl rfl hRs)⟩
    · push_neg at hA
      exact R_member h1 hk hp hs hA

#print axioms LA_of_NSP2
#print axioms R_member
#print axioms slice_members

end RelaxedCollatz.Hole35Light
