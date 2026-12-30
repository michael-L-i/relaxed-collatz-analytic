import Attempts.hole35.ColumnLight

/-!
# Track `hole35`, round 300 (ledger A824): row-count parity, thin parity, the class swap, and the thin F-parity theorem

Paper statements: notes §1399 (thin type-F branches never fail by row count), §1407 (parity reduction), §1413 (mod-4 class swap).

* `rows_auto`     : `x ∈ A`, `x < B_(j+2)`, `x ≡ j (mod 2)` ⟹ `x` has a representation with at most `j` nonzero rows
                    (so "row-count failure at `j`" forces `x ≡ j + 1 (mod 2)`).
* `Bq_mod_four`   : `B_k ≡ 0 (mod 4)` for even `k`, `≡ 1` for odd `k`.
* `thin_parity`   : `q = 2p + B_k` with `q ≡ 0, 3 (mod 4)` ⟹ `p ≡ k (mod 2)`.
* `class_swap`    : `(p + 2·3^j) % 4 = (p + 2) % 4` (thin classes {0,3} ↔ bulk classes {1,2}).
* `thin_F_parity` : **for thin `q = 2p + B_(j+3)` with `p + 1 = 2^l + 3r` (`l ≥ 1`) and type-F remainder
                    `r_F = r + 2·3^j − 2^l ∈ A`, `r_F < 2·3^j`: `r_F` has a representation with at most `j` nonzero rows**
                    (the type-F branch never fails by row count).
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem rows_auto {x c j : Nat} (hA : InA c x) (hx : x < Bq (j + 2)) (hp : x % 2 = j % 2) :
    ∃ a : List Nat, a.Pairwise (· ≥ ·) ∧ (∀ y ∈ a, 1 ≤ y) ∧ (∀ y ∈ a, y ≤ c) ∧ a.length ≤ j ∧ mOf a = x := by
  obtain ⟨l, hpw, hb, hl⟩ := hA
  obtain ⟨a, z, rfl, ha1, hap⟩ := split_zeros l hpw
  rw [mOf_split] at hl
  have hbnd := Bq_le_mOf a ha1
  have hpar := mOf_parity a ha1
  have hx' : x < Bq (j + 1 + 1) := hx
  have hle : a.length ≤ j + 1 := le_of_Bq_lt (by omega)
  refine ⟨a, hap, ha1, fun y hy => hb y (List.mem_append_left _ hy), ?_, hl⟩
  omega

theorem Bq_mod_four (k : Nat) : Bq k % 4 = if k % 2 = 0 then 0 else 1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [Bq]
    | 1 => simp [Bq]
    | k + 2 =>
      have h := ih k (by omega)
      have e : Bq (k + 2) = 9 * Bq k + 4 := by simp only [Bq]; ring
      rw [e]
      split_ifs at h ⊢ with h1 h2 h2 <;> omega

theorem thin_parity {p k : Nat} (hq : (2 * p + Bq k) % 4 = 0 ∨ (2 * p + Bq k) % 4 = 3) : p % 2 = k % 2 := by
  have hB := Bq_mod_four k
  split_ifs at hB with h <;> omega

theorem class_swap (p j : Nat) : (p + 2 * 3 ^ j) % 4 = (p + 2) % 4 := by
  have h := three_pow_odd j
  omega

/-- **Thin F-parity theorem.** -/
theorem thin_F_parity {p j l r rF c : Nat} (hthin : (2 * p + Bq (j + 3)) % 4 = 0 ∨ (2 * p + Bq (j + 3)) % 4 = 3)
    (hl : 1 ≤ l) (hpr : p + 1 = 2 ^ l + 3 * r) (hF : rF + 2 ^ l = r + 2 * 3 ^ j) (hA : InA c rF)
    (hsmall : rF < 2 * 3 ^ j) :
    ∃ a : List Nat, a.Pairwise (· ≥ ·) ∧ (∀ y ∈ a, 1 ≤ y) ∧ (∀ y ∈ a, y ≤ c) ∧ a.length ≤ j ∧ mOf a = rF := by
  have hpk := thin_parity hthin
  have h2l : 2 ^ l % 2 = 0 := by
    obtain ⟨b, rfl⟩ : ∃ b, l = b + 1 := ⟨l - 1, by omega⟩
    rw [Nat.pow_succ]; omega
  have h3 := three_pow_odd j
  have hB := two_Bq (j + 2)
  have e : 3 ^ (j + 2) = 9 * 3 ^ j := by rw [Nat.pow_add]; ring
  have hsize : rF < Bq (j + 2) := by omega
  have hpar : rF % 2 = j % 2 := by omega
  exact rows_auto hA hsize hpar

#print axioms rows_auto
#print axioms Bq_mod_four
#print axioms thin_parity
#print axioms class_swap
#print axioms thin_F_parity

end RelaxedCollatz.Hole35Light
