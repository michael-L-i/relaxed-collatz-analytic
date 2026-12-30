import Attempts.hole35.ThinDescentLight

/-!
# Track `hole35`, round 414 (ledger A938): two-unit holes descend along a lag-(1,1) periodic piece

Paper: notes §1913–§1916.  TC-shaped thin holes `ζ = 2^a + 5·3^(k−1)` (`ζ = 2δ − 1`) have T-child
`ζ_t = (ζ − 3^k)/2 = 2^(a−1) + 3^(k−1)` — a TWO-UNIT number.  Two-unit numbers descend inside their family:

* `two_unit_descent` : if `δ` is a hole with `2δ = 2^b + 3^c + 1`, `b ≥ 2`, `c ≥ 3`, `2^b < 3^c`, and
  `2δ' = 2^(b−1) + 3^(c−1) + 1`, then `δ = 2δ' + B_(c−1)` and `δ'` is a hole (`T_descent`, size alternative
  `δ' < B_c`).
So a hole at `(b, c)` forces a hole at `(b − 1, c − 1)` while `2^b < 3^c`: a periodic lag piece `(p, b) = (1, 1)`,
ratio `2/3`, prime support of `3 − 2 = 1` (no extra primes) — exactly the compressing pieces of the Codex follow-up.
The piece ends when the ratio `2^b/3^c` (multiplied by `3/2` per step) crosses `1`.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem two_unit_descent {δ δ' b c : Nat} (hb : 2 ≤ b) (hc : 3 ≤ c) (hreg : 2 ^ b < 3 ^ c)
    (hz : 2 * δ = 2 ^ b + 3 ^ c + 1) (hz' : 2 * δ' = 2 ^ (b - 1) + 3 ^ (c - 1) + 1)
    (hole : ∀ d, ¬ InA d δ) : δ = 2 * δ' + Bq (c - 1) ∧ ∀ d, ¬ InA d δ' := by
  have hB := two_Bq (c - 1)
  have hB1 := two_Bq c
  have e3 : 3 ^ c = 3 * 3 ^ (c - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have e2 : 2 ^ b = 2 * 2 ^ (b - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have h27 : 9 ≤ 3 ^ (c - 1) := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ (c - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hBc : Bq c = 3 * Bq (c - 1) + 1 := by
    rw [show c = (c - 1) + 1 by omega]; rfl
  rw [e3, e2] at hz hreg
  rw [e3] at hB1
  have he : δ = 2 * δ' + Bq (c - 1) := by
    generalize 3 ^ (c - 1) = P at hz hz' hB hreg h27
    generalize 2 ^ (b - 1) = Q at hz hz' hreg
    omega
  refine ⟨he, T_descent hole he (Or.inl ?_)⟩
  rw [show c - 1 + 1 = c by omega, hBc]
  generalize 3 ^ (c - 1) = P at hz hz' hB hreg h27
  generalize 2 ^ (b - 1) = Q at hz hz' hreg
  omega

/-- Control: `2118` (`ζ = 4235 = 2^11 + 3^7`, a hole, child of the thin hole `7516`) and `877`
(`ζ = 1753 = 2^10 + 3^6`): `2118 = 2·877 + B_6`. -/
example : 2118 = 2 * 877 + Bq 6 := by decide

/-- **Sharp form**: the two-unit step works up to ratio `2^b/3^(c−1) < 4 − 4/3^(c−1)` (i.e. `2^b/3^c < 4/3`),
the exact boundary of the root window `R_(c−1)`; beyond it `δ` is a two-unit ROOT. -/
theorem two_unit_descent' {δ δ' b c : Nat} (hb : 2 ≤ b) (hc : 2 ≤ c) (hreg : 2 ^ b + 4 < 4 * 3 ^ (c - 1))
    (hz : 2 * δ = 2 ^ b + 3 ^ c + 1) (hz' : 2 * δ' = 2 ^ (b - 1) + 3 ^ (c - 1) + 1)
    (hole : ∀ d, ¬ InA d δ) : δ = 2 * δ' + Bq (c - 1) ∧ ∀ d, ¬ InA d δ' := by
  have hB := two_Bq (c - 1)
  have e3 : 3 ^ c = 3 * 3 ^ (c - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have e2 : 2 ^ b = 2 * 2 ^ (b - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hBc : Bq c = 3 * Bq (c - 1) + 1 := by
    rw [show c = (c - 1) + 1 by omega]; rfl
  rw [e3, e2] at hz; rw [e2] at hreg
  have he : δ = 2 * δ' + Bq (c - 1) := by
    generalize 3 ^ (c - 1) = P at hz hz' hB hreg
    generalize 2 ^ (b - 1) = Q at hz hz' hreg
    omega
  refine ⟨he, T_descent hole he (Or.inl ?_)⟩
  rw [show c - 1 + 1 = c by omega, hBc]
  generalize 3 ^ (c - 1) = P at hz hz' hB hreg
  generalize 2 ^ (b - 1) = Q at hz hz' hreg
  omega

/-- **Line descent**: a hole at `(b, c)` forces holes at `(b − i, c − i)` as long as every intermediate point
stays below the root boundary. -/
theorem two_unit_line : ∀ (m b c δ : Nat), m + 2 ≤ b → m + 2 ≤ c →
    (∀ i < m, 2 ^ (b - i) + 4 < 4 * 3 ^ (c - i - 1)) → 2 * δ = 2 ^ b + 3 ^ c + 1 → (∀ d, ¬ InA d δ) →
    ∃ δ', 2 * δ' = 2 ^ (b - m) + 3 ^ (c - m) + 1 ∧ ∀ d, ¬ InA d δ' := by
  intro m
  induction m with
  | zero => intro b c δ _ _ _ hz hole; exact ⟨δ, by simpa using hz, hole⟩
  | succ n ih =>
    intro b c δ hb hc hreg hz hole
    have hodd : (2 ^ (b - 1) + 3 ^ (c - 1) + 1) % 2 = 0 := by
      have h1 : 2 ^ (b - 1) % 2 = 0 := by
        rw [show b - 1 = (b - 2) + 1 by omega, Nat.pow_succ]; simp
      have h2 : 3 ^ (c - 1) % 2 = 1 := Nat.pow_mod 3 (c - 1) 2 ▸ by simp
      omega
    obtain ⟨-, hole'⟩ := two_unit_descent' (δ' := (2 ^ (b - 1) + 3 ^ (c - 1) + 1) / 2) (by omega) (by omega)
      (by simpa using hreg 0 (by omega)) hz (by omega) hole
    obtain ⟨δ'', h1, h2⟩ := ih (b - 1) (c - 1) _ (by omega) (by omega)
      (fun i hi => by
        have := hreg (i + 1) (by omega)
        rwa [show b - 1 - i = b - (i + 1) by omega, show c - 1 - i - 1 = c - (i + 1) - 1 by omega])
      (by omega) hole'
    exact ⟨δ'', by rwa [show b - 1 - n = b - (n + 1) by omega, show c - 1 - n = c - (n + 1) by omega] at h1, h2⟩

/-- **TC child**: a hole of TC shape `2δ − 1 = 2^a + 5·3^(k−1)` with `2^a < 4·3^(k−1)` (band `β < 1`) T-descends at
column `k` to the two-unit hole `2t − 1 = 2^(a−1) + 3^(k−1)`. -/
theorem tc_child {δ t a k : Nat} (ha : 2 ≤ a) (hk : 2 ≤ k) (hband : 2 ^ a < 4 * 3 ^ (k - 1))
    (hz : 2 * δ = 2 ^ a + 5 * 3 ^ (k - 1) + 1) (ht : 2 * t = 2 ^ (a - 1) + 3 ^ (k - 1) + 1)
    (hole : ∀ d, ¬ InA d δ) : δ = 2 * t + Bq k ∧ ∀ d, ¬ InA d t := by
  have hB := two_Bq k
  have hB1 := two_Bq (k + 1)
  have e3 : 3 ^ k = 3 * 3 ^ (k - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have e4 : 3 ^ (k + 1) = 9 * 3 ^ (k - 1) := by
    rw [show k + 1 = (k - 1) + 2 by omega, Nat.pow_add]; norm_num; ring
  have e2 : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  rw [e3] at hB; rw [e4] at hB1; rw [e2] at hz hband
  have he : δ = 2 * t + Bq k := by
    generalize 3 ^ (k - 1) = P at hz ht hB hB1 hband
    generalize 2 ^ (a - 1) = Q at hz ht hband
    omega
  refine ⟨he, T_descent hole he (Or.inl ?_)⟩
  generalize 3 ^ (k - 1) = P at hz ht hB hB1 hband
  generalize 2 ^ (a - 1) = Q at hz ht hband
  omega

#print axioms two_unit_descent
#print axioms two_unit_descent'
#print axioms two_unit_line
#print axioms tc_child

end RelaxedCollatz.Hole35Light
