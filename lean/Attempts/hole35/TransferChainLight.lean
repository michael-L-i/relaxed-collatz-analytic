import Attempts.hole35.TransferLight

/-!
# Track `hole35`, round 435 (ledger A959): the full transfer closure — every plus family `W = 3^r + cOf e`

Paper: notes §1993–§1996.  Iterating `plus_transfer` (A958) with nondecreasing exponents: a plus point of family `W₀`
becomes, after the transfers `e = [a_r, …, a_1]` (nonincreasing as a list, applied from the end), a plus point of family
`3^|e|·W₀ + cOf e`, `|e|` levels up.

* `transfer_chain` : the iterated transfer, with rows `+|e|` and head `≤ s + B − 1` for any bound `B` on the digits.
* `plus_line_closure` : for every nonincreasing `e` with digits `≥ 2`, every line of the plus family
  `W = 3^|e| + cOf e` has a finite hole segment, at all levels and all lines (from the two-unit family, A958).
  This is the whole transfer closure of `W = 1` (census: 70/97 plus lines).
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem transfer_chain {K W y R H s v A : Nat} (hs : 1 ≤ s) (hA : 1 ≤ A) (hH : H ≤ s + A - 1) (hr : Rep y R H)
    (hy : 2 * y = W * 2 ^ s + K * 3 ^ v + 1) :
    ∀ e : List Nat, e.Pairwise (· ≥ ·) → (∀ x ∈ e, A ≤ x) → ∀ B, (∀ x ∈ e, x ≤ B) → A ≤ B →
      ∃ Y, Rep Y (R + e.length) (s + B - 1) ∧
        2 * Y = (3 ^ e.length * W + cOf e) * 2 ^ s + K * 3 ^ (v + e.length) + 1 := by
  intro e
  induction e with
  | nil =>
    intro _ _ B _ hAB
    exact ⟨y, hr.mono (by simp) (by omega), by simpa [cOf] using hy⟩
  | cons h t ih =>
    intro hp hlow B hup hAB
    rw [List.pairwise_cons] at hp
    obtain ⟨hht, hpt⟩ := hp
    have hAh : A ≤ h := hlow h (by simp)
    obtain ⟨Y, hrY, hY⟩ := ih hpt (fun x hx => hlow x (by simp [hx])) h (fun x hx => hht x hx) hAh
    obtain ⟨hr2, hY2⟩ := plus_transfer (a := h) (by omega) le_rfl (by omega) hrY hY
    refine ⟨_, hr2.mono (by simp; omega) (by have := hup h (by simp); omega), ?_⟩
    rw [hY2]
    simp only [List.length_cons, cOf]
    rw [show v + t.length + 1 = v + (t.length + 1) by ring, Nat.pow_succ]
    ring

/-- **Every line of every plus family `W = 3^|e| + cOf e` (`e` nonincreasing, digits `≥ 2`).** -/
theorem plus_line_closure (e : List Nat) (hp : e.Pairwise (· ≥ ·)) (hlow : ∀ x ∈ e, 2 ≤ x)
    (P p q i j : Nat) {b c δ : Nat}
    (hb : b = 10 + 103 * P + 19 * p + 3 * q + j) (hc : c = 4 + 65 * P + 12 * p + 2 * q + j + i + 1)
    (hδ : 2 * δ = (3 ^ e.length + cOf e) * 2 ^ (b + 1) + 3 ^ (c + e.length + 3) + 1) : ∃ x, InA x δ := by
  obtain ⟨z0, hr0, hz0⟩ := stair10365_iter (K := 13) (s := 10) (v := 4) (by norm_num) base15' (by norm_num) P
  obtain ⟨z1, hr1, hz1⟩ := stair1912_iter (K := 13) (s := 10 + 103 * P) (v := 4 + 65 * P) (by omega)
    (hr0.mono le_rfl (by omega)) hz0 p
  obtain ⟨z2, hr2, hz2⟩ := line_raise_iter (K := 13) (s := 10 + 103 * P + 19 * p) (v := 4 + 65 * P + 12 * p)
    (by omega) (hr1.mono le_rfl (by omega)) hz1 q
  set y := (2 ^ b + 13 * 3 ^ c + 1) / 2 with hydef
  have p2 : 2 ^ b % 2 = 0 := by rw [show b = (b - 1) + 1 by omega, Nat.pow_succ]; simp
  have p3 : 3 ^ c % 2 = 1 := Nat.pow_mod 3 c 2 ▸ by simp
  have hy : 2 * y = 2 ^ b + 13 * 3 ^ c + 1 := by omega
  have hry := two_unit_K (K := 13) (zb := z2) (R := 3 + 65 * P + 12 * p + 2 * q)
    (sb := 10 + 103 * P + 19 * p + 3 * q) (vb := 4 + 65 * P + 12 * p + 2 * q) (i := i) (j := j) (y := y)
    (b := b) (c := c) (by omega) (hr2.mono le_rfl (by omega)) hz2 (by omega) (by omega) hy
  have hy' : 2 * y = 1 * 2 ^ b + 13 * 3 ^ c + 1 := by rw [one_mul]; exact hy
  obtain ⟨Y, hrY, hY⟩ := transfer_chain (A := 2) (by omega) (by norm_num) (show b + 1 ≤ b + 2 - 1 by omega) hry hy' e hp hlow
    (cOf e + 2) (fun x hx => by have := le_cOf e x hx; omega) (by omega)
  refine plus_line_member_K13 (W := 3 ^ e.length + cOf e) (i := b + 1) (c := c + e.length + 3)
    (by omega) (by omega) hδ ?_ (RB_of_Rep (hrY.mono (by omega) le_rfl))
  rw [hY, show b + 1 - 1 = b by omega, show c + e.length + 3 - 3 = c + e.length by omega, mul_one]

/-- **General peel base**: every line of every plus family `W = 3^|e|·(2^m − 3) + cOf e` (`m ≥ 2`, `e` nonincreasing,
digits `≥ m`), from the minus-1 family (walks + raises) peeled with `2^m = 3·1 + (2^m − 3)`. -/
theorem plus_line_closure_m (m : Nat) (hm : 2 ≤ m) (e : List Nat) (hp : e.Pairwise (· ≥ ·)) (hlow : ∀ x ∈ e, m ≤ x)
    (P p q i j : Nat) {W0 s v δ : Nat} (hW0 : 3 + W0 = 2 ^ m)
    (hs : s = 10 + 103 * P + 19 * p + 3 * q + j) (hv : v = 4 + 65 * P + 12 * p + 2 * q + j + i)
    (hδ : 2 * δ = (3 ^ e.length * W0 + cOf e) * 2 ^ (s + 1) + 3 ^ (v + e.length + 4) + 1) : ∃ x, InA x δ := by
  obtain ⟨z0, hr0, hz0⟩ := stair10365_iter (K := 13) (s := 10) (v := 4) (by norm_num) base15' (by norm_num) P
  obtain ⟨z1, hr1, hz1⟩ := stair1912_iter (K := 13) (s := 10 + 103 * P) (v := 4 + 65 * P) (by omega)
    (hr0.mono le_rfl (by omega)) hz0 p
  obtain ⟨z2, hr2, hz2⟩ := line_raise_iter (K := 13) (s := 10 + 103 * P + 19 * p) (v := 4 + 65 * P + 12 * p)
    (by omega) (hr1.mono le_rfl (by omega)) hz1 q
  obtain ⟨z3, hz3, hr3⟩ := walkB_up (K := 13) (sb := 10 + 103 * P + 19 * p + 3 * q) (vb := 4 + 65 * P + 12 * p + 2 * q)
    (by omega) (hr2.mono le_rfl (by omega)) hz2 j
  obtain ⟨z4, hz4, hr4⟩ := walkA_up (K := 13) (s := 10 + 103 * P + 19 * p + 3 * q + j)
    (v := 4 + 65 * P + 12 * p + 2 * q + j) (by omega) (by omega) hr3 hz3 i
  have hz4' : 2 * z4 + 1 * 2 ^ s = 13 * 3 ^ v + 1 := by
    rw [one_mul, hs, hv]; rw [show 4 + 65 * P + 12 * p + 2 * q + j + i = 4 + 65 * P + 12 * p + 2 * q + j + i by rfl]
    exact hz4
  obtain ⟨hrY, hY⟩ := peel_plus (K := 13) (w' := 1) (W := W0) (z := z4) (H := s) (s := s) (v := v) (m := m)
    (by omega) (by omega) (by omega) (hr4.mono le_rfl (by omega)) hz4' (by omega)
  obtain ⟨Y, hrY2, hY2⟩ := transfer_chain (A := m) (by omega) (by omega) (le_refl _) hrY hY e hp hlow
    (cOf e + m) (fun x hx => by have := le_cOf e x hx; omega) (by omega)
  refine plus_line_member_K13 (W := 3 ^ e.length * W0 + cOf e) (i := s + 1) (c := v + e.length + 4)
    (by omega) (by omega) hδ ?_ (RB_of_Rep (hrY2.mono (by omega) le_rfl))
  rw [hY2, show s + 1 - 1 = s by omega, show v + e.length + 4 - 3 = v + 1 + e.length by omega]

#print axioms plus_line_closure_m

#print axioms transfer_chain
#print axioms plus_line_closure

end RelaxedCollatz.Hole35Light
