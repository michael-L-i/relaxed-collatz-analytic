import Attempts.hole35.UpperLight
import Attempts.hole35.Class21Light

/-!
# Track `hole35`, round 312 (ledger A836): the double step through upper-band nodes, and `LB2`

Paper: notes §1539.  At a bulk upper-band node `u` (top `k + 1`), `T(u) = 2t + B_k` with `t ≡ k (mod 2)`, `t < B_(k+2)`:
`t ∈ A` gives `t` a representation with `≤ k` rows (`rows_auto`), hence `T(u) ∈ A` with exactly `k` rows, hence
`u = 2·T(u) + B_(k+1) ∈ A`.

* `column_rows`   : `column_success` with the row count recorded (the built representation has exactly `k` nonzero rows).
* `double_member` : `t ∈ A`, `t ≡ k (mod 2)`, `t < B_(k+2)` ⟹ `2(2t + B_k) + B_(k+1) ∈ A`.
* `LB2`, `LB2_member` : lower-band certificates extended by the double step; every certified number is a member.
* `CERT21'`, `relaxedCoverage_of_CERT21'` : the coverage reduction with the extended certificates.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem column_rows {a : List Nat} {c k : Nat} (hap : a.Pairwise (· ≥ ·)) (hb : ∀ x ∈ a, x ≤ c)
    (hk : a.length ≤ k) :
    ∃ b : List Nat, b.Pairwise (· ≥ ·) ∧ (∀ y ∈ b, 1 ≤ y) ∧ (∀ y ∈ b, y ≤ c + 1) ∧ b.length = k ∧
      mOf b = 2 * mOf a + Bq k := by
  refine ⟨a.map (· + 1) ++ List.replicate (k - a.length) 1, ?_, ?_, ?_, by simp; omega, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨hap.map _ (fun x y hxy => Nat.add_le_add_right hxy 1), ?_, ?_⟩
    · exact List.pairwise_replicate.mpr (Or.inr (le_refl 1))
    · intro x hx y hy
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
      have := List.eq_of_mem_replicate hy
      omega
  · intro y hy
    rcases List.mem_append.mp hy with h1 | h1
    · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1; omega
    · have := List.eq_of_mem_replicate h1; omega
  · intro y hy
    rcases List.mem_append.mp hy with h1 | h1
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h1
      have := hb u hu; omega
    · have := List.eq_of_mem_replicate h1; omega
  · rw [mOf_append, mOf_lift, mOf_replicate_one, List.length_map]
    have e := Bq_add a.length (k - a.length)
    rw [show a.length + (k - a.length) = k by omega] at e
    omega

/-- **Double step.** -/
theorem double_member {t k : Nat} (ht : ∃ c, InA c t) (hpar : t % 2 = k % 2) (hsize : t < Bq (k + 2)) :
    ∃ c, InA c (2 * (2 * t + Bq k) + Bq (k + 1)) := by
  obtain ⟨c, hc⟩ := ht
  obtain ⟨a, hap, _, hac, hlen, hmo⟩ := rows_auto hc hsize hpar
  obtain ⟨b, hbp, _, hbc, hblen, hbmo⟩ := column_rows hap hac hlen
  have h2 := column_success hbp hbc (show b.length ≤ k + 1 by omega)
  rw [hbmo, hmo] at h2
  exact ⟨c + 1 + 1, h2⟩

/-- Lower-band certificates with the double step. -/
inductive LB2 : Nat → Prop
  | small {h : Nat} : h < 9 → h % 3 ≠ 2 → LB2 h
  | step {h t k : Nat} : h = 2 * t + Bq k → (t < Bq (k + 1) ∨ (t % 2 = k % 2 ∧ t < Bq (k + 2))) → LB2 t → LB2 h
  | dstep {h t k : Nat} : h = 2 * (2 * t + Bq k) + Bq (k + 1) → t % 2 = k % 2 → t < Bq (k + 2) → LB2 t → LB2 h

theorem LB2_member {h : Nat} (hl : LB2 h) : ∃ c, InA c h := by
  induction hl with
  | small h9 h3 => exact small_member h9 h3
  | step he hs _ ih => exact ascend_member ih he hs
  | dstep he hp hs _ ih => rw [he]; exact double_member ih hp hs

/-- **CERT₂₁′**: CERT₂₁ with the extended certificates. -/
def CERT21' : Prop :=
  ∀ N : ℕ, N % 32 = 21 → ∃ m h D1 : ℕ, 2 * 3 ^ m < D1 ∧ 2 * D1 < 7 * 3 ^ m ∧ D1 % 4 = 0 ∧
    2 * D1 + 17 * 3 ^ m + 27 * 3 ^ m * N = 2 ^ h ∧ LB2 (D1 / 4 - Bq m)

theorem relaxedCoverage_of_CERT21' (hC : CERT21') : ∀ n : ℕ, 0 < n → Reach n := by
  apply relaxedCoverage_of_class21
  intro N hN
  obtain ⟨m, h, D1, hlo, hhi, h4, heq, hLB⟩ := hC N hN
  obtain ⟨c, hc⟩ := LB2_member hLB
  exact reach_of_C5A_at (by omega) ⟨m, h, D1, c, hlo, hhi, h4, heq, hc⟩

#print axioms double_member
#print axioms LB2_member
#print axioms relaxedCoverage_of_CERT21'

end RelaxedCollatz.Hole35Light
