import Attempts.hole35.Compose32Light

/-!
# Track `hole35`, round 462 (ledger A986): no strictly decreasing staircase when `j ≠ k` (Beatty constructions impossible)

Paper: notes §2041–§2044 (A982).  A strictly decreasing list `e` (`|e| = n ≥ 2`) with the natural cap `2^x ∣ u`
(`x ∈ e`) and `3^n·2^s = u + cOf e` is forced to be consecutive from `s`, with `u = 2^(s+n)`:

* `strict_core` : `u = 2^(s + n)` and head `= s + n − 1`.
* `no_strict_staircase` : a strictly decreasing `e`, `|e| = k ≥ 2`, `cOf e = 2^s·(3^k − 2^j)`, `2^j ≤ 3^k`, digits
  `≤ j + s` ⟹ `j = k`.  So at every lower approximant with `j > k` a staircase repeats a digit (an even tripling, A982):
  Sturmian/Beatty (strictly decreasing) constructions of SHARP-HIT staircases are impossible.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

/-- From `3^(m+1)·2^s = u + cOf (a :: t)` get `u₁` with `3u₁ = u + 2^a`, `3^m·2^s = u₁ + cOf t`, and `2^a ∣ u₁`. -/
theorem strict_peel {a u s : Nat} {t : List Nat} (hcap : 2 ^ a ∣ u)
    (heq : 3 ^ (t.length + 1) * 2 ^ s = u + cOf (a :: t)) :
    ∃ u₁, 3 * u₁ = u + 2 ^ a ∧ 3 ^ t.length * 2 ^ s = u₁ + cOf t ∧ 2 ^ a ∣ u₁ := by
  have hc : cOf (a :: t) = 3 * cOf t + 2 ^ a := rfl
  rw [hc, Nat.pow_succ, show 3 ^ t.length * 3 * 2 ^ s = 3 * (3 ^ t.length * 2 ^ s) by ring] at heq
  have hle : cOf t ≤ 3 ^ t.length * 2 ^ s := by omega
  refine ⟨3 ^ t.length * 2 ^ s - cOf t, by omega, by omega, ?_⟩
  have h3 : 2 ^ a ∣ 3 * (3 ^ t.length * 2 ^ s - cOf t) := by
    have : 3 * (3 ^ t.length * 2 ^ s - cOf t) = u + 2 ^ a := by omega
    rw [this]; exact Nat.dvd_add hcap (dvd_refl _)
  exact (Nat.Coprime.pow_left a (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left h3

theorem strict_core : ∀ (rest : List Nat) (a b u s : Nat), (a :: b :: rest).Pairwise (· > ·) →
    (∀ x ∈ a :: b :: rest, 2 ^ x ∣ u) → 3 ^ (a :: b :: rest).length * 2 ^ s = u + cOf (a :: b :: rest) →
    u = 2 ^ (s + (a :: b :: rest).length) ∧ a + 1 = s + (a :: b :: rest).length := by
  intro rest
  induction rest with
  | nil =>
    intro a b u s hp hcap heq
    have hab : b < a := by
      have := List.pairwise_cons.mp hp; exact this.1 b (by simp)
    obtain ⟨u₁, h1, h2, h3⟩ := strict_peel (t := [b]) (hcap a (by simp)) heq
    simp only [List.length_cons, List.length_nil, pow_one, cOf, mul_zero, zero_add] at h2
    -- h2 : 3 * 2^s = u₁ + 2^b ; 2^a ∣ u₁ with a > b
    have hb_dvd : 2 ^ b ∣ u₁ := Nat.pow_dvd_of_le_of_pow_dvd hab.le h3
    have hbs : b ≤ s := by
      have : 2 ^ b ∣ 3 * 2 ^ s := by rw [h2]; exact Nat.dvd_add hb_dvd (dvd_refl _)
      have := (Nat.Coprime.pow_left b (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left this
      exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp this
    have hbeq : b = s := by
      by_contra hne
      have hlt : b + 1 ≤ s := by omega
      have d1 : 2 ^ (b + 1) ∣ u₁ := Nat.pow_dvd_of_le_of_pow_dvd (by omega) h3
      have d2 : 2 ^ (b + 1) ∣ 3 * 2 ^ s := Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 hlt) 3
      have d3 : 2 ^ (b + 1) ∣ 2 ^ b := by
        rw [h2] at d2; exact (Nat.dvd_add_right d1).mp d2
      have := Nat.le_of_dvd (Nat.two_pow_pos b) d3
      rw [Nat.pow_succ] at this; have := Nat.two_pow_pos b; omega
    subst hbeq
    have hu1 : u₁ = 2 ^ (b + 1) := by rw [Nat.pow_succ]; omega
    have has : a ≤ b + 1 := by
      rw [hu1] at h3; exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h3
    have ha : a = b + 1 := by omega
    subst ha
    show u = 2 ^ (b + 2) ∧ b + 1 + 1 = b + 2
    refine ⟨?_, rfl⟩
    rw [hu1] at h1
    rw [show b + 2 = (b + 1) + 1 by ring, Nat.pow_succ]; omega
  | cons c rest' ih =>
    intro a b u s hp hcap heq
    have hp' := List.pairwise_cons.mp hp
    have hab : b < a := hp'.1 b (by simp)
    obtain ⟨u₁, h1, h2, h3⟩ := strict_peel (t := b :: c :: rest') (hcap a (by simp)) heq
    have hcap' : ∀ x ∈ b :: c :: rest', 2 ^ x ∣ u₁ := fun x hx =>
      Nat.pow_dvd_of_le_of_pow_dvd (hp'.1 x hx).le h3
    obtain ⟨hu1, hb⟩ := ih b c u₁ s hp'.2 hcap' h2
    set n := (b :: c :: rest').length with hn
    have hle : a ≤ s + n := by
      rw [hu1] at h3; exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h3
    have ha : a = s + n := by omega
    have hlen : (a :: b :: c :: rest').length = n + 1 := rfl
    rw [hlen]
    refine ⟨?_, by omega⟩
    rw [hu1, ha] at h1
    rw [show s + (n + 1) = (s + n) + 1 by ring, Nat.pow_succ]; omega

/-- **No strictly decreasing staircase at `(j, k)` with `j ≠ k`, `k ≥ 2`.** -/
theorem no_strict_staircase {e : List Nat} {s j k : Nat} (hp : e.Pairwise (· > ·)) (hlen : e.length = k)
    (hk : 2 ≤ k) (hjk : 2 ^ j ≤ 3 ^ k) (hcap : ∀ x ∈ e, x ≤ j + s)
    (hc : cOf e = 2 ^ s * (3 ^ k - 2 ^ j)) : j = k := by
  obtain ⟨a, b, rest, rfl⟩ : ∃ a b rest, e = a :: b :: rest := by
    match e, hlen with
    | a :: b :: rest, _ => exact ⟨a, b, rest, rfl⟩
    | [], h => simp at h; omega
    | [a], h => simp at h; omega
  have heq : 3 ^ (a :: b :: rest).length * 2 ^ s = 2 ^ (s + j) + cOf (a :: b :: rest) := by
    rw [hlen, hc, Nat.mul_sub, Nat.pow_add]
    have : 2 ^ s * 2 ^ j ≤ 2 ^ s * 3 ^ k := Nat.mul_le_mul_left _ hjk
    rw [mul_comm (3 ^ k) (2 ^ s)]; omega
  have hcapu : ∀ x ∈ a :: b :: rest, 2 ^ x ∣ 2 ^ (s + j) := fun x hx =>
    Nat.pow_dvd_pow 2 (by have := hcap x hx; omega)
  obtain ⟨hu, -⟩ := strict_core rest a b (2 ^ (s + j)) s hp hcapu heq
  rw [hlen] at hu
  have := Nat.pow_right_injective (le_refl 2) hu
  omega

#print axioms strict_core
#print axioms no_strict_staircase

end RelaxedCollatz.Hole35Light
