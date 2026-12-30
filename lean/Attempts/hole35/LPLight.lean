import Attempts.hole35.GenLineLight

/-!
# Track `hole35`, round 428 (ledger A952): Conjecture LP is a theorem — line-preserving moves exist only on two-unit lines

Paper: notes §1965–§1968.  A951 conjectured: if `e` is nonincreasing of length `k` with digits `≤ k` and
`(3^k − 2^k) ∣ cOf e`, the quotient is a power of 2.  Proof (all `k`): put `u_0 = q·2^k`, `3u_(l+1) = u_l + 2^(e_l)`,
so `3^k u_k = u_0 + cOf e` and `u_k = q`.  Then `y_l = u_l / 2^(e_l)` is a positive integer with `3 ∣ y_l + 1`, hence
`y_l ≥ 2`, i.e. `u_l ≥ 2u_(l+1)`; so `u_k ≤ u_0 / 2^k = q` with equality only if `y_0 = 2`, i.e. `q·2^k = 2^(e_0+1)`.
(Equivalently: the mirror relaxed game `x ↦ 2x, x ↦ (x+1)/3` has no cycle with `k` thirds and `k` doublings other than
`1 ↔ 2`, because the product of `(1 + 1/y)` over the thirds must equal `(3/2)^k` while each factor is `≤ 3/2`.)

* `lp_core` : `3^|e|·v = u + cOf e`, `e` nonincreasing, `2^x ∣ u` for `x ∈ e`, `u > 0` ⟹ `2^|e|·v ≤ u`, and equality
  forces `u = 2^(head + 1)`.
* `LP` : `cOf e = q·(3^k − 2^k)`, `e` nonincreasing, length `k ≥ 1`, digits `≤ k` ⟹ `q = 1 ∨ q = 2`.
* `no_line_preserving` : a line-preserving `w`-twisted staircase (`cOf e = w·2^s·(3^k − 2^k)`, digits `≤ k`) forces
  `w·2^s ∈ {1, 2}`: only two-unit lines (`w = 1`) have line-preserving moves (A951's obstruction, now all-level).
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem lp_core : ∀ (e : List Nat), e.Pairwise (· ≥ ·) → ∀ u v : Nat, 0 < u → (∀ x ∈ e, 2 ^ x ∣ u) →
    3 ^ e.length * v = u + cOf e →
    2 ^ e.length * v ≤ u ∧ (∀ h t, e = h :: t → 2 ^ e.length * v = u → u = 2 ^ (h + 1)) := by
  intro e
  induction e with
  | nil =>
    intro _ u v _ _ heq
    simp [cOf] at heq
    refine ⟨by simp; omega, fun h t he => by simp at he⟩
  | cons h t ih =>
    intro hp u v hu hd heq
    rw [List.pairwise_cons] at hp
    obtain ⟨hht, hpt⟩ := hp
    obtain ⟨y, rfl⟩ := hd h (by simp)
    simp only [List.length_cons, cOf] at heq ⊢
    have e3 : 3 ^ (t.length + 1) * v = 3 * (3 ^ t.length * v) := by rw [Nat.pow_succ]; ring
    have e2 : 2 ^ (t.length + 1) * v = 2 * (2 ^ t.length * v) := by rw [Nat.pow_succ]; ring
    rw [e3] at heq; rw [e2]
    have hsum : 3 ∣ (2 ^ h * y + 2 ^ h) + 3 * cOf t := ⟨3 ^ t.length * v, by omega⟩
    have h3' : 3 ∣ 2 ^ h * y + 2 ^ h := (Nat.dvd_add_left (dvd_mul_right 3 (cOf t))).mp hsum
    have h3 : 3 ∣ 2 ^ h * (y + 1) := by rw [Nat.mul_add, mul_one]; exact h3'
    have hcop : Nat.Coprime 3 (2 ^ h) := Nat.Coprime.pow_right h (by decide)
    obtain ⟨m, hm⟩ := hcop.dvd_of_dvd_mul_left h3
    have hy1 : 1 ≤ y := by
      rcases Nat.eq_zero_or_pos y with h0 | h0
      · subst h0; simp at hu
      · exact h0
    have hm1 : 1 ≤ m := by omega
    have hp2 : 0 < 2 ^ h := Nat.two_pow_pos h
    have k1 : 2 ^ h * (y + 1) = 3 * (2 ^ h * m) := by rw [hm]; ring
    rw [Nat.mul_add, mul_one] at k1
    have heq' : 3 ^ t.length * v = 2 ^ h * m + cOf t := by omega
    have hd' : ∀ x ∈ t, 2 ^ x ∣ 2 ^ h * m := fun x hx =>
      Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 (hht x hx)) m
    obtain ⟨hIH, -⟩ := ih hpt (2 ^ h * m) v (Nat.mul_pos hp2 (by omega)) hd' heq'
    have hstep : 2 * (2 ^ h * m) ≤ 2 ^ h * y := by
      have : 2 * m ≤ y := by omega
      calc 2 * (2 ^ h * m) = 2 ^ h * (2 * m) := by ring
        _ ≤ 2 ^ h * y := Nat.mul_le_mul_left _ this
    refine ⟨by omega, ?_⟩
    intro h' t' he hEq
    obtain ⟨hh', -⟩ := List.cons.inj he
    subst hh'
    have hyy : 2 ^ h * (2 * m) = 2 ^ h * y := by
      have : 2 * (2 ^ h * m) = 2 ^ h * y := by omega
      rw [← this]; ring
    have hy2 : 2 * m = y := Nat.eq_of_mul_eq_mul_left hp2 hyy
    have : y = 2 := by omega
    rw [this, Nat.pow_succ]

theorem LP {e : List Nat} {k q : Nat} (hp : e.Pairwise (· ≥ ·)) (hlen : e.length = k) (hk : 1 ≤ k)
    (hcap : ∀ x ∈ e, x ≤ k) (hq0 : 0 < q) (hq : cOf e = q * (3 ^ k - 2 ^ k)) : q = 1 ∨ q = 2 := by
  have h23 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have heq : 3 ^ e.length * q = q * 2 ^ k + cOf e := by
    rw [hlen, hq, Nat.mul_sub, mul_comm (3 ^ k) q]
    have : q * 2 ^ k ≤ q * 3 ^ k := Nat.mul_le_mul_left _ h23
    omega
  have hd : ∀ x ∈ e, 2 ^ x ∣ q * 2 ^ k := fun x hx =>
    Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 (hcap x hx)) q
  obtain ⟨-, hEq⟩ := lp_core e hp (q * 2 ^ k) q (Nat.mul_pos hq0 (Nat.two_pow_pos k)) hd heq
  obtain ⟨h, t, rfl⟩ : ∃ h t, e = h :: t := by
    cases e with
    | nil => simp at hlen; omega
    | cons h t => exact ⟨h, t, rfl⟩
  have hu := hEq h t rfl (by rw [hlen]; ring)
  have hh : h ≤ k := hcap h (by simp)
  have hle : q * 2 ^ k ≤ 2 * 2 ^ k := by
    rw [hu, Nat.pow_succ, mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) hh)
  have : q ≤ 2 := Nat.le_of_mul_le_mul_right hle (Nat.two_pow_pos k)
  omega

/-- Only two-unit lines admit line-preserving twisted staircases. -/
theorem no_line_preserving {e : List Nat} {k w s : Nat} (hp : e.Pairwise (· ≥ ·)) (hlen : e.length = k)
    (hk : 1 ≤ k) (hcap : ∀ x ∈ e, x ≤ k) (hw : 0 < w) (hq : cOf e = w * 2 ^ s * (3 ^ k - 2 ^ k)) :
    w * 2 ^ s = 1 ∨ w * 2 ^ s = 2 :=
  LP hp hlen hk hcap (Nat.mul_pos hw (Nat.two_pow_pos s)) hq

#print axioms lp_core
#print axioms LP
#print axioms no_line_preserving

end RelaxedCollatz.Hole35Light
