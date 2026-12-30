import Attempts.hole35.ShadowIffLight

/-!
# Track `hole35`, round 393 (ledger A917): odd-numerator states in `(−2, −1)` via shadows of `−1`

Paper: notes §1829–§1832.  Lemma E covers `x ∈ (−2, 0]` with EVEN numerator.  An odd-numerator state
`x = −1 − 2^a σ/3^w` (`a ≥ 1`, `σ` odd) is 2-adically tied to `−1` to depth `a`; by `shadow_iff` it escapes iff some mirror
walk `1 → c` with `a` halvings has an escaping endpoint.  For `c = 1` (mirror returns `MR`):

* `shadow_E` : `MW b₀ 1 t a`, `σ` odd, `t < w`, `σ < 3^(w−t)` ⟹ `Esc (b₀·3^w + 2^a σ) w` (endpoint in Lemma E's window).
* `shadow_F` : `MW b₀ 1 t a`, `σ = 3^(w−t) + 2^e τ` with Lemma-F conditions ⟹ escape (endpoint is a Lemma-F state).
* `loop_walk` : `MW 1 1 a a` (the loop `1 → 2 → 1`, `a` times) — unconditional.
* `odd_lemmaE` : **every `x = −1 − 2^a σ/3^w` with `σ` odd, `a < w`, `σ < 3^(w−a)` escapes** (odd-numerator analogue of
  Lemma E on `u < (2/3)^a`; sharper `u < 2^a/3^(v−1)·…` from any `MR a v`).
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem shadow_E {b₀ w a t σ : Nat} (hW : MW b₀ 1 t a) (hσ : σ % 2 = 1) (ht : t < w) (hlt : σ < 3 ^ (w - t)) :
    Esc (b₀ * 3 ^ w + 2 ^ a * σ) w := by
  refine shadow hW (le_refl a) (by omega) ?_
  rw [Nat.sub_self, Nat.pow_zero, one_mul, one_mul]
  have hodd : 3 ^ (w - t) % 2 = 1 := Nat.pow_mod 3 (w - t) 2 ▸ (by simp)
  refine esc_even_window (3 ^ (w - t) - σ) (by omega) (by omega) ?_ ?_
  · generalize 3 ^ (w - t) = P at hodd hlt ⊢; omega
  · generalize 3 ^ (w - t) = P at hodd hlt ⊢; omega

theorem shadow_F {b₀ w a t e τ : Nat} (hW : MW b₀ 1 t a) (ht : t < w) (he : 1 ≤ e) (hew : e ≤ w - t)
    (hτ : τ % 2 = 1) (hlt : τ < 3 ^ (w - t - e + 1)) :
    Esc (b₀ * 3 ^ w + 2 ^ a * (3 ^ (w - t) + 2 ^ e * τ)) w := by
  refine shadow hW (le_refl a) (by omega) ?_
  rw [Nat.sub_self, Nat.pow_zero, one_mul, one_mul]
  have : 3 ^ (w - t) + (3 ^ (w - t) + 2 ^ e * τ) = 2 * 3 ^ (w - t) + 2 ^ e * τ := by ring
  rw [this]
  exact esc_lemmaF e he (w - t) τ hew hτ hlt

theorem loop_walk : ∀ a, MW 1 1 a a := by
  intro a
  induction a with
  | zero => exact MW.refl
  | succ a ih =>
    have h2 : MW 1 2 (a + 1) a := by simpa using MW.tri ih (by norm_num)
    simpa using MW.half h2 (by norm_num)

/-- **Odd-numerator Lemma E.** -/
theorem odd_lemmaE {w a σ : Nat} (hσ : σ % 2 = 1) (haw : a < w) (hlt : σ < 3 ^ (w - a)) :
    Esc (3 ^ w + 2 ^ a * σ) w := by
  simpa using shadow_E (loop_walk a) hσ haw hlt

/-- Control: `x = −1 − 2·1/27` (`w = 3`, `a = 1`, `σ = 1`): odd numerator `29`, escapes. -/
example : Esc (3 ^ 3 + 2 ^ 1 * 1) 3 := odd_lemmaE (by norm_num) (by norm_num) (by norm_num)

#print axioms shadow_E
#print axioms shadow_F
#print axioms odd_lemmaE

end RelaxedCollatz.Hole35Light
