import Attempts.hole35.WindowShadowLight

/-!
# Track `hole35`, round 392 (ledger A916): the shadow decomposition is EXACT

Paper: notes §1825–§1828.  For a state `N = b₀·3^w + 2^a σ` (`b₀ ≥ 1`) — a rational 2-adically tied to the negative
integer `−b₀` to depth `a` — every escaping walk splits into a shadow prefix with exactly `a` halvings, tracking a mirror
walk `b₀ → c`, and a continuation from `c·3^(w−t) + σ` (`unshadow`).  With `shadow` (A915) this gives

* `shadow_iff` : `Esc (b₀·3^w + 2^a σ) w ↔ ∃ c t, MW b₀ c t a ∧ t ≤ w ∧ Esc (c·3^(w−t) + σ) (w−t)`.

So escape of a window state with `v₂(s) = a` is exactly the existence of a mirror walk `2 → c` with `a` halvings whose
shadow endpoint escapes.  The A915 case (`c = 1`, Lemma E) is one branch; the surviving branches end at other `c`.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem MW_prepend_tri {b : Nat} (hb : 1 ≤ b) : ∀ {c t h : Nat}, MW (3 * b - 1) c t h → MW b c (t + 1) h := by
  intro c t h hw
  induction hw with
  | refl => exact MW.tri MW.refl hb
  | tri _ hc ih => exact MW.tri ih hc
  | half _ hc ih => exact MW.half ih hc

theorem MW_prepend_half {b : Nat} (hb : b % 2 = 0) : ∀ {c t h : Nat}, MW (b / 2) c t h → MW b c t (h + 1) := by
  intro c t h hw
  induction hw with
  | refl => simpa using MW.half (MW.refl (b₀ := b)) hb
  | tri _ hc ih => exact MW.tri ih hc
  | half _ hc ih => exact MW.half ih hc

/-- **Unshadowing.** -/
theorem unshadow {σ : Nat} : ∀ {N L : Nat}, Esc N L → ∀ b e, 1 ≤ b → N = b * 3 ^ L + 2 ^ e * σ →
    ∃ c t, MW b c t e ∧ t ≤ L ∧ Esc (c * 3 ^ (L - t) + σ) (L - t) := by
  intro N L h
  induction h with
  | @stop N L hw hle =>
    intro b e hb hN
    rcases Nat.eq_zero_or_pos e with he | he
    · subst he; exact ⟨b, 0, MW.refl, by omega, by simpa [hN] using Esc.stop hw hle⟩
    · exfalso
      have e3 : 3 ^ L = 3 * 3 ^ (L - 1) := by rw [← Nat.pow_succ']; congr 1; omega
      have : 3 ^ L ≤ b * 3 ^ L := Nat.le_mul_of_pos_left _ hb
      have hP : 1 ≤ 3 ^ (L - 1) := Nat.one_le_pow _ _ (by norm_num)
      rw [e3] at this hN
      generalize 3 ^ (L - 1) = P at this hP hle hN
      generalize b * (3 * P) = Q at this hN
      omega
  | @tri N L hw hlt hE ih =>
    intro b e hb hN
    rcases Nat.eq_zero_or_pos e with he | he
    · subst he; exact ⟨b, 0, MW.refl, by omega, by simpa [hN] using Esc.tri hw hlt hE⟩
    · have e3 : 3 ^ L = 3 * 3 ^ (L - 1) := by rw [← Nat.pow_succ']; congr 1; omega
      have hN' : N - 3 ^ (L - 1) = (3 * b - 1) * 3 ^ (L - 1) + 2 ^ e * σ := by
        rw [hN, e3]
        have hP : 1 ≤ 3 ^ (L - 1) := Nat.one_le_pow _ _ (by norm_num)
        generalize 3 ^ (L - 1) = P at hP
        generalize 2 ^ e * σ = E
        have h1 : (3 * b - 1) * P + P = b * (3 * P) := by
          have : 3 * b - 1 + 1 = 3 * b := by omega
          calc (3 * b - 1) * P + P = (3 * b - 1 + 1) * P := by ring
            _ = 3 * b * P := by rw [this]
            _ = b * (3 * P) := by ring
        omega
      obtain ⟨c, t, hW, ht, hE'⟩ := ih (3 * b - 1) e (by omega) hN'
      refine ⟨c, t + 1, MW_prepend_tri hb hW, by omega, ?_⟩
      rw [show L - (t + 1) = L - 1 - t by omega]; exact hE'
  | @half N L hpar hE ih =>
    intro b e hb hN
    rcases Nat.eq_zero_or_pos e with he | he
    · subst he; exact ⟨b, 0, MW.refl, by omega, by simpa [hN] using Esc.half hpar hE⟩
    · have ee : 2 ^ e = 2 * 2 ^ (e - 1) := by rw [← Nat.pow_succ']; congr 1; omega
      have hodd : 3 ^ L % 2 = 1 := Nat.pow_mod 3 L 2 ▸ (by simp)
      have hbev : b % 2 = 0 := by
        rw [hN, ee] at hpar
        have : (b * 3 ^ L + 2 * 2 ^ (e - 1) * σ) % 2 = (b * 3 ^ L) % 2 := by
          rw [show 2 * 2 ^ (e - 1) * σ = 2 * (2 ^ (e - 1) * σ) by ring, Nat.add_mul_mod_self_left]
        rw [this, Nat.mul_mod, hodd] at hpar
        simpa using hpar
      obtain ⟨b', rfl⟩ : ∃ b', b = 2 * b' := ⟨b / 2, by omega⟩
      have hN' : N / 2 = b' * 3 ^ L + 2 ^ (e - 1) * σ := by
        rw [hN, ee]
        have : 2 * b' * 3 ^ L + 2 * 2 ^ (e - 1) * σ = 2 * (b' * 3 ^ L + 2 ^ (e - 1) * σ) := by ring
        rw [this, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
      obtain ⟨c, t, hW, ht, hE'⟩ := ih b' (e - 1) (by omega) hN'
      refine ⟨c, t, ?_, ht, hE'⟩
      have := MW_prepend_half (b := 2 * b') (by omega) (by simpa using hW)
      rwa [show e - 1 + 1 = e by omega] at this

/-- **The shadow decomposition is exact.** -/
theorem shadow_iff {b₀ w a σ : Nat} (hb : 1 ≤ b₀) :
    Esc (b₀ * 3 ^ w + 2 ^ a * σ) w ↔ ∃ c t, MW b₀ c t a ∧ t ≤ w ∧ Esc (c * 3 ^ (w - t) + σ) (w - t) := by
  constructor
  · intro h; exact unshadow h b₀ a hb rfl
  · rintro ⟨c, t, hW, ht, hE⟩
    exact shadow hW (le_refl a) ht (by simpa using hE)

#print axioms unshadow
#print axioms shadow_iff

end RelaxedCollatz.Hole35Light
