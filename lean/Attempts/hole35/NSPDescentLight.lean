import Attempts.hole35.ThinAnchorLight

/-!
# Track `hole35`, round 422 (ledger A946): pair descent of NSP₂ counterexamples; NSP₁ ⟹ the thin top-column part of NSP₂

Paper: notes §1945–§1948.  Let `(t, y = t + 2·3^n)` be a hole pair with `t ≡ n`, `t < 2·3^n`; `y` has top column `n`.

* `nsp2_descent_top` : if `t = 2r + B_n` (top column `n`) and `r < B_n`, the pair descends to the hole pair
  `(r, r + 3^n)` (`B_(n+1) = B_n + 3^n`).
* `NSP2_thin_top_of_NSP1` : so under `NSP1`, a hole `t = 2r + B_n` with `r ≡ n` (thin `t`), `r < B_n` has
  `t + 2·3^n ∈ A`.
* `nsp2_descent_low` : if `t = 2r + B_c` with `c + 2 ≤ n`, `c ≡ n`, then `y = 2(r + D) + B_n` with
  `4D = 3^c + 3^(n+1)` (`D = a_i·3^c`, `a_i = (1 + 3^(2i+1))/4 = 7, 61, …` for `c = n − 2i`) and, `r` and `y` holes,
  `r + D` is a hole: the pair descends to `(r, r + a_i·3^c)`, `r < 2·3^c`.
Census: the dominant descended type `a = 7` is at base rate (2 vs 2.11), so — as for NSP₁ (A943) — no pair-descent proof.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem nsp2_descent_top {t r n : Nat} (ht : t = 2 * r + Bq n) (hr : r < Bq n)
    (holet : ∀ c, ¬ InA c t) (holey : ∀ c, ¬ InA c (t + 2 * 3 ^ n)) :
    (∀ c, ¬ InA c r) ∧ (∀ c, ¬ InA c (r + 3 ^ n)) := by
  have hB := two_Bq n
  have hB1 : Bq (n + 1) = 3 * Bq n + 1 := rfl
  refine ⟨T_descent holet ht (Or.inl (by omega)), T_descent holey (k := n) ?_ (Or.inl (by omega))⟩
  omega

theorem NSP2_thin_top_of_NSP1 (h : NSP1) {t r n : Nat} (ht : t = 2 * r + Bq n) (hr : r < Bq n)
    (hpar : r % 2 = n % 2) (holet : ∀ c, ¬ InA c t) : ∃ c, InA c (t + 2 * 3 ^ n) := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hr0, hr1⟩ := nsp2_descent_top ht hr holet hcon
  obtain ⟨c, hc⟩ := h r n hpar hr hr0
  exact hr1 c hc

theorem nsp2_descent_low {t r n c D : Nat} (hcn : c + 2 ≤ n) (hD : 4 * D = 3 ^ c + 3 ^ (n + 1))
    (ht : t = 2 * r + Bq c) (hr : r < 2 * 3 ^ c)
    (hs : r < Bq (c + 1) ∨ (r % 2 = c % 2 ∧ r < Bq (c + 2)))
    (holet : ∀ e, ¬ InA e t) (holey : ∀ e, ¬ InA e (t + 2 * 3 ^ n)) :
    t + 2 * 3 ^ n = 2 * (r + D) + Bq n ∧ (∀ e, ¬ InA e r) ∧ (∀ e, ¬ InA e (r + D)) := by
  have hBc := two_Bq c
  have hBn := two_Bq n
  have hBn1 := two_Bq (n + 1)
  have e1 : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ]; ring
  have e2 : 9 * 3 ^ c ≤ 3 ^ n := by
    calc 9 * 3 ^ c = 3 ^ (c + 2) := by rw [Nat.pow_add]; ring
      _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) hcn
  rw [e1] at hD hBn1
  have hid : t + 2 * 3 ^ n = 2 * (r + D) + Bq n := by omega
  refine ⟨hid, T_descent holet ht hs, T_descent holey hid (Or.inl ?_)⟩
  omega

#print axioms nsp2_descent_top
#print axioms NSP2_thin_top_of_NSP1
#print axioms nsp2_descent_low

end RelaxedCollatz.Hole35Light
