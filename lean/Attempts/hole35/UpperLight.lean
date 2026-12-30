import Attempts.hole35.ParityLight

/-!
# Track `hole35`, round 301 (ledger A825): the row-count size bound and the top transfer at upper-band nodes

Paper statements: notes §1459 (row-excess bound: `x < B_(j+1)` ⟹ at most `j` nonzero rows) and §1448 (top transfer:
at an upper node, `T(u) ∈ A ⟺ T(u)` has a `(k−1)`-row representation `∨ T²(u) ∈ A`).

* `rows_le_of_lt` : `x ∈ A`, `x < B_(j+1)` ⟹ a representation of `x` with at most `j` nonzero rows.
* `mOf_lower`     : with all rows nonzero, `mOf a = 2·mOf (a.map (·−1)) + B_(len a)` (one `T` step on representations).
* `Bq_mod_two`    : `B_k ≡ k (mod 2)`.
* `top_transfer`  : **for `B_(k+1) ≤ t < B_(k+2)` with `t ≡ k + 1 (mod 2)`:
                    `t ∈ A ⟺ (t has a representation with ≤ k − 1 nonzero rows) ∨ (t − B_(k+1))/2 ∈ A`.**
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem rows_le_of_lt {x c j : Nat} (hA : InA c x) (hx : x < Bq (j + 1)) :
    ∃ a : List Nat, a.Pairwise (· ≥ ·) ∧ (∀ y ∈ a, 1 ≤ y) ∧ (∀ y ∈ a, y ≤ c) ∧ a.length ≤ j ∧ mOf a = x := by
  obtain ⟨l, hpw, hb, hl⟩ := hA
  obtain ⟨a, z, rfl, ha1, hap⟩ := split_zeros l hpw
  rw [mOf_split] at hl
  have hbnd := Bq_le_mOf a ha1
  exact ⟨a, hap, ha1, fun y hy => hb y (List.mem_append_left _ hy), le_of_Bq_lt (by omega), hl⟩

theorem mOf_lower (a : List Nat) (h : ∀ y ∈ a, 1 ≤ y) : mOf a = 2 * mOf (a.map (· - 1)) + Bq a.length := by
  induction a with
  | nil => simp [mOf, Bq]
  | cons x t ih =>
    have hx : 1 ≤ x := h x (by simp)
    have iht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    obtain ⟨b, rfl⟩ : ∃ b, x = b + 1 := ⟨x - 1, by omega⟩
    have h1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    simp only [List.map_cons, mOf, List.length_cons, Bq, Nat.add_sub_cancel, Nat.pow_succ, iht]
    omega

theorem Bq_mod_two (k : Nat) : Bq k % 2 = k % 2 := by
  have h := Bq_mod_four k
  split_ifs at h with h1 <;> omega

/-- **Top transfer at an upper-band node.** -/
theorem top_transfer {t k : Nat} (hlo : Bq (k + 1) ≤ t) (hhi : t < Bq (k + 2)) (hpar : t % 2 = (k + 1) % 2) :
    (∃ c, InA c t) ↔
      ((∃ (a : List Nat) (c : Nat), a.Pairwise (· ≥ ·) ∧ (∀ y ∈ a, y ≤ c) ∧ a.length + 1 ≤ k ∧ mOf a = t) ∨
        ∃ c, InA c ((t - Bq (k + 1)) / 2)) := by
  have hBp := Bq_mod_two (k + 1)
  have hB2 : Bq (k + 2) = 3 * Bq (k + 1) + 1 := rfl
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨a, hap, ha1, hac, hlen, hmo⟩ := rows_le_of_lt hc (show t < Bq (k + 1 + 1) from hhi)
    have hpa := mOf_parity a ha1
    by_cases hsmall : a.length + 1 ≤ k
    · exact Or.inl ⟨a, c, hap, hac, hsmall, hmo⟩
    · right
      have hfull : a.length = k + 1 := by omega
      have hlow := mOf_lower a ha1
      rw [hfull, hmo] at hlow
      refine ⟨c, a.map (· - 1), hap.map _ (fun x y hxy => Nat.sub_le_sub_right hxy 1), ?_, ?_⟩
      · intro y hy
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
        have := hac u hu; omega
      · omega
  · rintro (⟨a, c, hap, hac, hlen, hmo⟩ | ⟨c, hc⟩)
    · exact ⟨c, a, hap, hac, hmo⟩
    · have ht2 : (t - Bq (k + 1)) / 2 < Bq (k + 1 + 1) := by
        show (t - Bq (k + 1)) / 2 < Bq (k + 2); omega
      obtain ⟨a, hap, ha1, hac, hlen, hmo⟩ := rows_le_of_lt hc ht2
      have hcol := column_success hap hac hlen
      rw [hmo] at hcol
      have e : 2 * ((t - Bq (k + 1)) / 2) + Bq (k + 1) = t := by omega
      rw [e] at hcol
      exact ⟨c + 1, hcol⟩

#print axioms rows_le_of_lt
#print axioms mOf_lower
#print axioms top_transfer

end RelaxedCollatz.Hole35Light
