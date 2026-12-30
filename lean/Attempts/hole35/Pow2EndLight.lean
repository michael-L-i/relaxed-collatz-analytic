import Attempts.hole35.TightLight

/-!
# Track `hole35`, round 367 (ledger A891): power-of-two endpoints reduce to returns at tight steps

Paper: notes §1733–§1736.  A mirror walk `1 → 2^a` with `k` halvings followed by `a` halvings is a return `1 → 1` with
`k + a` halvings (`mrb_pow2_to_mr`).  Conversely (`mr_to_mrb_pow2`, `1 ≤ a ≤ 5`): a return with `k + a` halvings whose
last tripling comes after the `k`-th halving ends either with the loop `1 → 2 → 1` (a return with `k + a − 1` halvings and
`v − 1` triplings) or not at all (the other endings `2^e`, `e ∈ {0, 2, 3, 4}`, are impossible mod 3).  So if the loop
alternative is excluded — e.g. at a tight step with `v = v_b(k + a)` — then `MRb k v (2^a) ↔ MR (k + a) v`.
For `a ≥ 6` the ending `11 → 32 → … → 1` (`e = 5`) appears and the equivalence needs more.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem mrb_pow2_to_mr {k v a : Nat} (h : MRb k v (2 ^ a)) : MR (k + a) v := by
  obtain ⟨l, hl, hp, hb, he⟩ := h
  refine ⟨l, hl, hp, fun x hx => by have := hb x hx; omega, ?_⟩
  rw [Nat.pow_add]; exact he

theorem mr_to_mrb_pow2 {k v a : Nat} (ha1 : 1 ≤ a) (ha : a ≤ 5) (h : MR (k + a) v)
    (hno : ¬ MR (k + a - 1) (v - 1)) : MRb k v (2 ^ a) := by
  obtain ⟨l, hl, hp, hb, he⟩ := h
  cases l with
  | nil =>
    simp at hl; subst hl
    simp [cOf] at he
    have : 2 ≤ 2 ^ (k + a) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k + a) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  | cons h t =>
    have hpt := List.pairwise_cons.mp hp
    by_cases hhk : h ≤ k
    · refine ⟨h :: t, hl, hp, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with h1 | h1
        · omega
        · have := hpt.1 x h1; omega
      · rw [← Nat.pow_add]; exact he
    · exfalso
      have hhb := hb h List.mem_cons_self
      obtain ⟨e, he1⟩ : ∃ e, h + e = k + a := ⟨k + a - h, by omega⟩
      have hel : e ≤ 4 := by omega
      simp only [cOf, List.length_cons] at he hl
      have h3 : 3 ^ v = 3 * 3 ^ t.length := by rw [← hl, Nat.pow_succ]; ring
      have hpow : 2 ^ (k + a) = 2 ^ h * 2 ^ e := by rw [← he1, Nat.pow_add]
      rw [hpow, h3] at he
      have hm := two_pow_mod_three h
      rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4) with rfl | rfl | rfl | rfl | rfl
      · -- e = 0: 3 | 2·2^h
        simp at he; omega
      · -- e = 1: the loop ending, a return with k+a-1 halvings and v-1 triplings
        apply hno
        refine ⟨t, by omega, hpt.2, ?_, ?_⟩
        · intro x hx; have := hpt.1 x hx; omega
        · have hv : v - 1 = t.length := by omega
          have hk : k + a - 1 = h := by omega
          rw [hv, hk]; simp at he; omega
      · -- e = 2: 3 | 5·2^h
        simp at he; omega
      · -- e = 3: cOf t + 3·2^h = 3^|t| is impossible mod 3
        simp at he
        cases t with
        | nil => simp [cOf] at he; have : 1 ≤ 2 ^ h := Nat.one_le_two_pow; omega
        | cons h' t' =>
          simp only [cOf, List.length_cons] at he
          rw [Nat.pow_succ] at he
          have hm' := two_pow_mod_three h'
          omega
      · -- e = 4: 3 | 17·2^h
        simp at he; omega

#print axioms mrb_pow2_to_mr
#print axioms mr_to_mrb_pow2

end RelaxedCollatz.Hole35Light
