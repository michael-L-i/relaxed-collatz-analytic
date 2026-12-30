import Attempts.hole35.WindowRecLight

/-!
# Track `hole35`, round 391 (ledger A915): window states shadow mirror returns — Ξ-completeness for `v₂ ≥ 10` from MR

Paper: notes §1821–§1824.  A window state `x = −2 − s/3^w` with `s = 2^a σ` (`σ` odd) agrees 2-adically with the integer
`−2` to depth `a`, so for its first `a` halvings it can follow any relaxed walk of the negative integer `−2`, i.e. any
mirror walk `b ↦ 3b − 1`, `b ↦ b/2` of `b = 2` (`MW`).  Along the walk the state is `b·3^(w−t) + 2^(a−h)σ` at level
`w − t` (`shadow`).  A mirror walk `2 → 1` with `a` halvings and `t` triplings is a mirror return `MR a (t+1)` without its
first tripling `1 → 2`; it ends at `y = −(3^(w−t) + σ)/3^(w−t) ∈ (−2, −1)` with even numerator once `σ < 3^(w−t)`, and
Lemma E finishes (`window_MR`).  With `t + 1 = v*(a)` the size condition holds for every window state (`u < 1/2`).

* `MW` : mirror walks with triplings `t` and halvings `h`.
* `shadow` : `MW b₀ b t h`, `h ≤ a`, `t ≤ w`, `Esc (b·3^(w−t) + 2^(a−h)σ) (w−t)` ⟹ `Esc (b₀·3^w + 2^a σ) w`.
* `window_MR` : `MW 2 1 t a`, `σ` odd, `t < w`, `σ < 3^(w−t)` ⟹ `Esc (2·3^w + 2^a σ) w`.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

/-- Mirror walks `b ↦ 3b − 1`, `b ↦ b/2` from `b₀`, with `t` triplings and `h` halvings. -/
inductive MW (b₀ : Nat) : Nat → Nat → Nat → Prop
  | refl : MW b₀ b₀ 0 0
  | tri {b t h : Nat} : MW b₀ b t h → 1 ≤ b → MW b₀ (3 * b - 1) (t + 1) h
  | half {b t h : Nat} : MW b₀ b t h → b % 2 = 0 → MW b₀ (b / 2) t (h + 1)

/-- **Shadowing.** -/
theorem shadow {b₀ w a σ : Nat} : ∀ {b t h : Nat}, MW b₀ b t h → h ≤ a → t ≤ w →
    Esc (b * 3 ^ (w - t) + 2 ^ (a - h) * σ) (w - t) → Esc (b₀ * 3 ^ w + 2 ^ a * σ) w := by
  intro b t h hw
  induction hw with
  | refl => intro _ _ hE; simpa using hE
  | @tri b t h _ hb ih =>
    intro hh ht hE
    apply ih hh (by omega)
    have hL : 1 ≤ w - t := by omega
    have e3 : 3 ^ (w - t) = 3 * 3 ^ (w - t - 1) := by rw [← Nat.pow_succ']; congr 1; omega
    have hP : 1 ≤ 3 ^ (w - t - 1) := Nat.one_le_pow _ _ (by norm_num)
    refine Esc.tri hL ?_ ?_
    · rw [e3]
      have : 3 ^ (w - t - 1) ≤ b * 3 ^ (w - t - 1) := Nat.le_mul_of_pos_left _ hb
      generalize 3 ^ (w - t - 1) = P at hP this ⊢
      generalize 2 ^ (a - h) * σ = E
      have : P < b * (3 * P) := by nlinarith
      omega
    · have e : b * 3 ^ (w - t) + 2 ^ (a - h) * σ - 3 ^ (w - t - 1)
          = (3 * b - 1) * 3 ^ (w - (t + 1)) + 2 ^ (a - h) * σ := by
        rw [e3, show w - (t + 1) = w - t - 1 by omega]
        generalize 3 ^ (w - t - 1) = P at hP
        generalize 2 ^ (a - h) * σ = E
        have h1 : (3 * b - 1) * P + P = b * (3 * P) := by
          have : 3 * b - 1 + 1 = 3 * b := by omega
          calc (3 * b - 1) * P + P = (3 * b - 1 + 1) * P := by ring
            _ = 3 * b * P := by rw [this]
            _ = b * (3 * P) := by ring
        omega
      rw [e, show w - t - 1 = w - (t + 1) by omega]
      exact hE
  | @half b t h _ hb ih =>
    intro hh ht hE
    apply ih (by omega) ht
    have eh : 2 ^ (a - h) = 2 * 2 ^ (a - (h + 1)) := by rw [← Nat.pow_succ']; congr 1; omega
    obtain ⟨c, rfl⟩ : ∃ c, b = 2 * c := ⟨b / 2, by omega⟩
    have hev : (2 * c * 3 ^ (w - t) + 2 ^ (a - h) * σ) % 2 = 0 := by
      rw [eh]; generalize 3 ^ (w - t) = P; generalize 2 ^ (a - (h + 1)) = Q
      have : 2 * c * P + 2 * Q * σ = 2 * (c * P + Q * σ) := by ring
      rw [this]; exact Nat.mul_mod_right 2 _
    refine Esc.half hev ?_
    have e : (2 * c * 3 ^ (w - t) + 2 ^ (a - h) * σ) / 2 = 2 * c / 2 * 3 ^ (w - t) + 2 ^ (a - (h + 1)) * σ := by
      rw [eh, show 2 * c / 2 = c by omega]
      generalize 3 ^ (w - t) = P; generalize 2 ^ (a - (h + 1)) = Q
      have : 2 * c * P + 2 * Q * σ = 2 * (c * P + Q * σ) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
    rw [e]; exact hE

/-- **Window states escape along a mirror walk `2 → 1`.** -/
theorem window_MR {w a t σ : Nat} (hW : MW 2 1 t a) (hσ : σ % 2 = 1) (ht : t < w) (hlt : σ < 3 ^ (w - t)) :
    Esc (2 * 3 ^ w + 2 ^ a * σ) w := by
  refine shadow hW (le_refl a) (by omega) ?_
  rw [Nat.sub_self, Nat.pow_zero, one_mul, one_mul]
  have hodd : 3 ^ (w - t) % 2 = 1 := Nat.pow_mod 3 (w - t) 2 ▸ (by simp)
  refine esc_even_window (3 ^ (w - t) - σ) (by omega) (by omega) ?_ ?_
  · generalize 3 ^ (w - t) = P at hodd hlt ⊢; omega
  · generalize 3 ^ (w - t) = P at hodd hlt ⊢; omega

/-- Control: the walk `2 → 5 → 14 → 7 → 20 → 59 → 176 → 88 → 44 → 22 → 11 → 32 → 16 → 8 → 4 → 2 → 1`
(`t = 6`, `a = 10`, i.e. `MR 10 7`) certifies the window states with `v₂(s) = 10`; e.g. `w = 9`, `s = 1024`. -/
example : Esc (2 * 3 ^ 9 + 2 ^ 10 * 1) 9 := by
  have hW : MW 2 1 6 10 := by
    have h1 : MW 2 5 1 0 := by simpa using MW.tri (MW.refl (b₀ := 2)) (by norm_num)
    have h2 : MW 2 14 2 0 := by simpa using MW.tri h1 (by norm_num)
    have h3 : MW 2 7 2 1 := by simpa using MW.half h2 (by norm_num)
    have h4 : MW 2 20 3 1 := by simpa using MW.tri h3 (by norm_num)
    have h5 : MW 2 59 4 1 := by simpa using MW.tri h4 (by norm_num)
    have h6 : MW 2 176 5 1 := by simpa using MW.tri h5 (by norm_num)
    have h7 : MW 2 88 5 2 := by simpa using MW.half h6 (by norm_num)
    have h8 : MW 2 44 5 3 := by simpa using MW.half h7 (by norm_num)
    have h9 : MW 2 22 5 4 := by simpa using MW.half h8 (by norm_num)
    have h10 : MW 2 11 5 5 := by simpa using MW.half h9 (by norm_num)
    have h11 : MW 2 32 6 5 := by simpa using MW.tri h10 (by norm_num)
    have h12 : MW 2 16 6 6 := by simpa using MW.half h11 (by norm_num)
    have h13 : MW 2 8 6 7 := by simpa using MW.half h12 (by norm_num)
    have h14 : MW 2 4 6 8 := by simpa using MW.half h13 (by norm_num)
    have h15 : MW 2 2 6 9 := by simpa using MW.half h14 (by norm_num)
    simpa using MW.half h15 (by norm_num)
  exact window_MR hW (by norm_num) (by norm_num) (by norm_num)

#print axioms shadow
#print axioms window_MR

end RelaxedCollatz.Hole35Light
