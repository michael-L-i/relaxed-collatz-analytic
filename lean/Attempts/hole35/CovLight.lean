import Attempts.hole35.ChainLight

/-!
# Track `hole35`, scoped attack round 43 (A570): the top-level bridge and the open converse (Cov) in the light development

* `inFL_top_iff`     : for `q < 3^v`: `B_v + q` is a staircase sum of length `v` iff `q` is in the stable set (some `A_c`).
* `ChainSet`, `CovOdd` : the exceptional family `{2^L + 3^v : 2^(L+1) + 1 < 3^v < 3·2^L}` and the OPEN statement
  "every odd `D` prime to 3 outside the chain is a staircase sum of some length" (the odd half of the `pow3inf` track's
  exact description of `C`, computed there for `D ≤ 4·10^8`; stronger than its (Cov)).
* `covOdd_iff_rescue` : `CovOdd` ⟺ every non-trivial hole `q < 3^v` with `B_v + q` odd and outside the chain is rescued at
  a lower level (`B_v + q ∈ F_m` for some `m < v`).
* `chainSet_not_stair` : the chain is disjoint from all `F_m` (restating `two_pow_add_three_pow_not_stair`).

Nothing here proves `CovOdd`.
-/

namespace RelaxedCollatz.Hole35Light

theorem Bq_succ (v : ℕ) : Bq (v + 1) = Bq v + 3 ^ v := by
  have h1 : Bq (v + 1) = 3 * Bq v + 1 := rfl
  have h2 := two_Bq v
  omega

theorem le_Bq (n : ℕ) : n ≤ Bq n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h1 : Bq (n + 1) = 3 * Bq n + 1 := rfl
    omega

theorem Bq_mod_three {v : ℕ} (hv : 1 ≤ v) : Bq v % 3 = 1 := by
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
  have h1 : Bq (w + 1) = 3 * Bq w + 1 := rfl
  omega

/-- **Top-level bridge.** -/
theorem inFL_top_iff {v q : ℕ} (hq : q < 3 ^ v) : InFL v (Bq v + q) ↔ ∃ c, InA c q := by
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
    have hq' : q < Bq (v + 1) := by rw [Bq_succ]; omega
    obtain ⟨l, hlen, hp, _, hm⟩ := truncate hA hq'
    have h1 := cOf_eq l
    rw [hlen] at h1
    exact ⟨l, hlen, hp, by omega⟩

/-- The exceptional chain. -/
def ChainSet (D : ℕ) : Prop := ∃ L v, 2 ^ (L + 1) + 1 < 3 ^ v ∧ 3 ^ v < 3 * 2 ^ L ∧ D = 2 ^ L + 3 ^ v

theorem chainSet_not_stair {D : ℕ} (h : ChainSet D) : ∀ m, ¬ InFL m D := by
  obtain ⟨L, v, h2, h1, rfl⟩ := h
  exact two_pow_add_three_pow_not_stair h1 h2

/-- **OPEN.** Every odd `D` prime to 3 outside the chain is a staircase sum of some length.  This is the odd half of the
exact description `C = {3 ∤ D} ∖ (E ∪ 2E)` computed in the `pow3inf` track; it is STRONGER than that track's (Cov)
(`D ≡ 5, 7 (mod 8)`, `3 ∤ D`), which it implies because every chain element is `≡ 1` or `3 (mod 8)` (that implication is
not stated in Lean). -/
def CovOdd : Prop := ∀ D : ℕ, D % 2 = 1 → D % 3 ≠ 0 → ¬ ChainSet D → ∃ m, InFL m D

/-- The rescue statement: every non-trivial hole below `3^v` whose number `B_v + q` is odd and outside the chain is a
staircase sum at a lower level. -/
def Rescue : Prop := ∀ v q : ℕ, q < 3 ^ v → (Bq v + q) % 2 = 1 → q % 3 ≠ 2 → (∀ c, ¬ InA c q) →
  ¬ ChainSet (Bq v + q) → ∃ m, m < v ∧ InFL m (Bq v + q)

/-- **`CovOdd` ⟺ `Rescue`.** -/
theorem covOdd_iff_rescue : CovOdd ↔ Rescue := by
  constructor
  · intro hC v q hq hodd hq3 hhole hch
    have hv1 : 1 ≤ v := by
      rcases Nat.eq_zero_or_pos v with h0 | h0
      · exfalso
        rw [h0, pow_zero] at hq
        have hq0 : q = 0 := by omega
        exact hhole 0 ⟨[], List.Pairwise.nil, (by intro x hx; cases hx), by rw [hq0]; rfl⟩
      · exact h0
    have hB3 := Bq_mod_three hv1
    obtain ⟨m, hm⟩ := hC (Bq v + q) hodd (by omega) hch
    refine ⟨m, ?_, hm⟩
    rcases Nat.lt_trichotomy m v with h | h | h
    · exact h
    · exfalso
      rw [h] at hm
      obtain ⟨c, hc⟩ := (inFL_top_iff hq).mp hm
      exact hhole c hc
    · exfalso
      obtain ⟨l, hlen, _, hc⟩ := hm
      have hmono := Bq_mono (show v + 1 ≤ m by omega)
      have hs := Bq_succ v
      have hge := cOf_eq l
      rw [hlen] at hge
      omega
  · intro hR D hodd h3 hch
    have hex : ∃ v, D < Bq (v + 1) := ⟨D, by have := le_Bq (D + 1); omega⟩
    classical
    have hv := Nat.find_spec hex
    have hlow : Bq (Nat.find hex) ≤ D := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
      · rw [h0]; exact Nat.zero_le _
      · obtain ⟨w, hw⟩ : ∃ w, Nat.find hex = w + 1 := ⟨Nat.find hex - 1, by omega⟩
        have hmin : ¬ (D < Bq (w + 1)) := Nat.find_min hex (by omega)
        rw [hw]; omega
    generalize Nat.find hex = v at hv hlow
    obtain ⟨q, rfl⟩ : ∃ q, D = Bq v + q := ⟨D - Bq v, by omega⟩
    have hq : q < 3 ^ v := by rw [Bq_succ] at hv; omega
    by_cases hmem : ∃ c, InA c q
    · exact ⟨v, (inFL_top_iff hq).mpr hmem⟩
    · have hhole : ∀ c, ¬ InA c q := fun c hc => hmem ⟨c, hc⟩
      have hv1 : 1 ≤ v := by
        rcases Nat.eq_zero_or_pos v with h0 | h0
        · exfalso
          rw [h0, pow_zero] at hq
          have hq0 : q = 0 := by omega
          exact hhole 0 ⟨[], List.Pairwise.nil, (by intro x hx; cases hx), by rw [hq0]; rfl⟩
        · exact h0
      have hB3 := Bq_mod_three hv1
      obtain ⟨m, _, hm⟩ := hR v q hq hodd (by omega) hhole hch
      exact ⟨m, hm⟩

#print axioms inFL_top_iff
#print axioms covOdd_iff_rescue

end RelaxedCollatz.Hole35Light
