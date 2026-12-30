import Attempts.hole35.Level2Light

/-!
# Track `hole35`, round 380 (ledger A904): the form invariant behind Theorem T (trap tower), kernel-checked

Paper: notes §1777–§1779.  A relaxed walk on a negative rational `x = −N/3^w` is encoded by integer states `(N, w)`:
tripling `x ↦ 3x + 1` is `(N, w) ↦ (N − 3^(w−1), w − 1)` (kept negative: `3^(w−1) < N`), halving is `(N, w) ↦ (N/2, w)`
for even `N`.  `RW N₀ w₀ N w t h`: state `(N, w)` reached from `(N₀, w₀)` with `t` triplings and `h` halvings.
"Escape" (reaching `x ≥ −1/3`, after which a tripling gives a value `≥ 0`) means a state with `1 ≤ w` and `N ≤ 3^(w−1)`.

`tower_form`: from `N₀ = Q·3^(w₀) + 2^(e₀)` with `Q·3^(w₀−1) < 2^(e₀)`, every reached state with `1 ≤ w` has the form
`A·3^w + 2^(e₀−h)` with `A ≥ 1`, `A·2^h ≤ Q·3^t` and `h < e₀`.  Hence `tower_no_escape` (no escape) and `tower_ratio`
(`2^h ≤ Q·3^t`: every walk has ratio `3^t/2^h ≥ 1/Q`).  These are the rational-endpoint steps of Theorem T.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

/-- Relaxed walks on negative rationals `−N/3^w`, recording triplings `t` and halvings `h`. -/
inductive RW (N₀ w₀ : Nat) : Nat → Nat → Nat → Nat → Prop
  | refl : RW N₀ w₀ N₀ w₀ 0 0
  | tri {N w t h : Nat} : RW N₀ w₀ N w t h → 1 ≤ w → 3 ^ (w - 1) < N → RW N₀ w₀ (N - 3 ^ (w - 1)) (w - 1) (t + 1) h
  | half {N w t h : Nat} : RW N₀ w₀ N w t h → N % 2 = 0 → RW N₀ w₀ (N / 2) w t (h + 1)

/-- **Form invariant.** -/
theorem tower_form {Q e₀ w₀ : Nat} (hQ : 1 ≤ Q) (he₀ : 1 ≤ e₀) (hsmall : Q * 3 ^ (w₀ - 1) < 2 ^ e₀) :
    ∀ {N w t h : Nat}, RW (Q * 3 ^ w₀ + 2 ^ e₀) w₀ N w t h → 1 ≤ w →
      ∃ A, N = A * 3 ^ w + 2 ^ (e₀ - h) ∧ 1 ≤ A ∧ A * 2 ^ h ≤ Q * 3 ^ t ∧ h < e₀ ∧ w + t = w₀ := by
  intro N w t h hr
  induction hr with
  | refl => intro _; exact ⟨Q, by simp, hQ, by simp, by omega, by simp⟩
  | @tri N w t h _ hw hlt ih =>
    intro hw'
    obtain ⟨A, hN, hA, hAb, hh, hwt⟩ := ih hw
    refine ⟨3 * A - 1, ?_, by omega, ?_, hh, by omega⟩
    · have e3 : 3 ^ w = 3 * 3 ^ (w - 1) := by
        rw [← Nat.pow_succ']; congr 1; omega
      rw [hN, e3]
      have : 1 ≤ 3 ^ (w - 1) := Nat.one_le_pow _ _ (by norm_num)
      generalize 3 ^ (w - 1) = P at this ⊢
      generalize 2 ^ (e₀ - h) = E
      have h1 : (3 * A - 1) * P + P = A * (3 * P) := by
        have : 3 * A - 1 + 1 = 3 * A := by omega
        calc (3 * A - 1) * P + P = (3 * A - 1 + 1) * P := by ring
          _ = 3 * A * P := by rw [this]
          _ = A * (3 * P) := by ring
      omega
    · have e3 : 3 ^ (t + 1) = 3 * 3 ^ t := by rw [Nat.pow_succ]; ring
      rw [e3]
      have : (3 * A - 1) * 2 ^ h ≤ 3 * A * 2 ^ h := Nat.mul_le_mul_right _ (by omega)
      calc (3 * A - 1) * 2 ^ h ≤ 3 * A * 2 ^ h := this
        _ = 3 * (A * 2 ^ h) := by ring
        _ ≤ 3 * (Q * 3 ^ t) := Nat.mul_le_mul_left 3 hAb
        _ = Q * (3 * 3 ^ t) := by ring
  | @half N w t h _ hpar ih =>
    intro hw'
    obtain ⟨A, hN, hA, hAb, hh, hwt⟩ := ih hw'
    -- N = A·3^w + 2^(e₀−h) is even and e₀ − h ≥ 1, so A is even
    have hE : 2 ^ (e₀ - h) = 2 * 2 ^ (e₀ - h - 1) := by
      rw [← Nat.pow_succ']; congr 1; omega
    have hodd : 3 ^ w % 2 = 1 := Nat.pow_mod 3 w 2 ▸ (by simp)
    have hAeven : A % 2 = 0 := by
      have h2 : (A * 3 ^ w + 2 * 2 ^ (e₀ - h - 1)) % 2 = 0 := by rw [← hE, ← hN]; exact hpar
      rw [Nat.add_mod, Nat.mul_mod, hodd, Nat.mul_mod_right] at h2
      simpa using h2
    obtain ⟨B, rfl⟩ : ∃ B, A = 2 * B := ⟨A / 2, by omega⟩
    have hB : 1 ≤ B := by omega
    -- h + 1 < e₀, otherwise 2^e₀ ≤ Q·3^t ≤ Q·3^(w₀−1)
    have hh' : h + 1 < e₀ := by
      by_contra hc
      have he : e₀ = h + 1 := by omega
      have ht : t ≤ w₀ - 1 := by omega
      have h1 : 2 ^ e₀ ≤ Q * 3 ^ t := by
        rw [he, Nat.pow_succ]
        calc 2 ^ h * 2 ≤ 2 * B * 2 ^ h := by nlinarith [Nat.one_le_two_pow (n := h)]
          _ ≤ Q * 3 ^ t := hAb
      have h2 : Q * 3 ^ t ≤ Q * 3 ^ (w₀ - 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) ht)
      omega
    refine ⟨B, ?_, hB, ?_, hh', hwt⟩
    · rw [hN, hE]
      have : e₀ - (h + 1) = e₀ - h - 1 := by omega
      rw [this]
      generalize 3 ^ w = P
      generalize 2 ^ (e₀ - h - 1) = E
      have : 2 * B * P + 2 * E = 2 * (B * P + E) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
    · rw [Nat.pow_succ]
      calc B * (2 ^ h * 2) = 2 * B * 2 ^ h := by ring
        _ ≤ Q * 3 ^ t := hAb

/-- **No escape**: every reached state with `1 ≤ w` stays below `−1/3`, i.e. `3^(w−1) < N`. -/
theorem tower_no_escape {Q e₀ w₀ N w t h : Nat} (hQ : 1 ≤ Q) (he₀ : 1 ≤ e₀) (hsmall : Q * 3 ^ (w₀ - 1) < 2 ^ e₀)
    (hr : RW (Q * 3 ^ w₀ + 2 ^ e₀) w₀ N w t h) (hw : 1 ≤ w) : 3 ^ (w - 1) < N := by
  obtain ⟨A, hN, hA, -, -, -⟩ := tower_form hQ he₀ hsmall hr hw
  have : 3 ^ (w - 1) < 3 ^ w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have : 3 ^ w ≤ A * 3 ^ w := Nat.le_mul_of_pos_left _ hA
  have : 0 < 2 ^ (e₀ - h) := Nat.two_pow_pos _
  omega

/-- **Ratio**: while `1 ≤ w`, every walk has `2^h ≤ Q·3^t` (ratio `3^t/2^h ≥ 1/Q`). -/
theorem tower_ratio {Q e₀ w₀ N w t h : Nat} (hQ : 1 ≤ Q) (he₀ : 1 ≤ e₀) (hsmall : Q * 3 ^ (w₀ - 1) < 2 ^ e₀)
    (hr : RW (Q * 3 ^ w₀ + 2 ^ e₀) w₀ N w t h) (hw : 1 ≤ w) : 2 ^ h ≤ Q * 3 ^ t := by
  obtain ⟨A, -, hA, hAb, -, -⟩ := tower_form hQ he₀ hsmall hr hw
  calc 2 ^ h ≤ A * 2 ^ h := Nat.le_mul_of_pos_left _ hA
    _ ≤ Q * 3 ^ t := hAb

#print axioms tower_form
#print axioms tower_no_escape
#print axioms tower_ratio

end RelaxedCollatz.Hole35Light
