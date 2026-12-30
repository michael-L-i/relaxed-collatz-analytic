import Attempts.hole35.GameLight

/-!
# Track `hole35`, scoped attack round 49 (A576): two items left by the audit of A575

* `inFL_top_iff'`  : the top-level bridge with the sharp bound `q < B_(v+1)`.
* `chainSet_mod_eight` : every element of the exceptional chain is `≡ 1` or `3 (mod 8)`.
* `Cov8` and `cov8_of_covOdd` : the `pow3inf` track's statement (Cov) — every `D ≡ 5, 7 (mod 8)` prime to 3 is a staircase
  sum of some length — follows from `CovOdd`.  (Both are OPEN; this is only the implication.)
-/

namespace RelaxedCollatz.Hole35Light

/-- **Top-level bridge, sharp bound.** -/
theorem inFL_top_iff' {v q : ℕ} (hq : q < Bq (v + 1)) : InFL v (Bq v + q) ↔ ∃ c, InA c q := by
  constructor
  · rintro ⟨l, hlen, hp, hc⟩
    have h1 := cOf_eq l
    rw [hlen] at h1
    have hm : mOf l = q := by omega
    refine ⟨q, l, hp, fun x hx => ?_, hm⟩
    have h2 := top_le l hp x hx
    have h3 : x < 2 ^ x := Nat.lt_two_pow_self
    omega
  · rintro ⟨c, hA⟩
    obtain ⟨l, hlen, hp, _, hm⟩ := truncate hA hq
    have h1 := cOf_eq l
    rw [hlen] at h1
    exact ⟨l, hlen, hp, by omega⟩

theorem three_pow_mod_eight (v : ℕ) : 3 ^ v % 8 = 1 ∨ 3 ^ v % 8 = 3 := by
  induction v with
  | zero => simp
  | succ v ih => rw [pow_succ]; omega

/-- Every chain element is `≡ 1` or `3 (mod 8)`. -/
theorem chainSet_mod_eight {D : ℕ} (h : ChainSet D) : D % 8 = 1 ∨ D % 8 = 3 := by
  obtain ⟨L, v, h2, h1, rfl⟩ := h
  have h8 := three_pow_mod_eight v
  have hL3 : 3 ≤ L := by
    rcases Nat.lt_or_ge L 3 with hlt | hge
    · exfalso
      have h3 : v = 0 ∨ 3 ^ v % 3 = 0 := by
        rcases Nat.eq_zero_or_pos v with h0 | h0
        · exact Or.inl h0
        · right
          obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
          rw [pow_succ]; omega
      have hLc : L = 0 ∨ L = 1 ∨ L = 2 := by omega
      rcases hLc with rfl | rfl | rfl
      · norm_num at h1 h2; omega
      · norm_num at h1 h2; omega
      · norm_num at h1 h2
        rcases h3 with h0 | h0
        · rw [h0] at h2; norm_num at h2
        · omega
    · exact hge
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 3 := ⟨L - 3, by omega⟩
  have e : 2 ^ (L' + 3) = 8 * 2 ^ L' := by rw [pow_add]; ring
  rw [e]
  omega

/-- The `pow3inf` track's (Cov): every `D ≡ 5` or `7 (mod 8)` prime to 3 is a staircase sum of some length.  OPEN. -/
def Cov8 : Prop := ∀ D : ℕ, (D % 8 = 5 ∨ D % 8 = 7) → D % 3 ≠ 0 → ∃ m, InFL m D

/-- **`CovOdd` implies (Cov).** -/
theorem cov8_of_covOdd (h : CovOdd) : Cov8 := by
  intro D h8 h3
  refine h D (by omega) h3 ?_
  intro hch
  have := chainSet_mod_eight hch
  omega

/-- Controls: `113 ≡ 1`, `3211 ≡ 3 (mod 8)`; and the bridge at `v = 1`, `q = 3 < B_2 = 4`: `B_1 + 3 = 4 = cOf [2] ∈ F_1`. -/
example : (113 : ℕ) % 8 = 1 ∧ (3211 : ℕ) % 8 = 3 := by decide
example : InFL 1 (Bq 1 + 3) := (inFL_top_iff' (v := 1) (q := 3) (by decide)).mpr ⟨2, [2], by decide, by decide, by decide⟩

#print axioms inFL_top_iff'
#print axioms chainSet_mod_eight
#print axioms cov8_of_covOdd

end RelaxedCollatz.Hole35Light
