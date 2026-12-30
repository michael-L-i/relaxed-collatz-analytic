import RelaxedCollatz.ClosedForm

/-!
# Staircase sums

A *staircase sum* is `cOf l = Σ 3^i 2^(l_i)` for a non-increasing list of exponents `l`
(see `RelaxedCollatz.ClosedForm`).  Two equivalent encodings are used by the tracks:

* `InC D` / `InCap h D`: `D = cOf l` for a non-increasing `l` (with all entries `≤ h`).
* `IsStair a h σ`: `σ = Σ_{j=1}^h 2^(j-1) 3^(s_j)` for some `a ≥ s_1 ≥ ⋯ ≥ s_h ≥ 0`, the form in
  which a staircase acts on the odd coordinate `2x + 1`.

## Main statements

* `IsStair.realize`: a staircase with the right divisibility is a legal forward path.
* `steer_of_stairCover`: the x-free covering statement `StairCover a h J` steers every `x > 0`
  into every class mod `2^J`.
-/

namespace RelaxedCollatz

/-! ## Staircase sums `cOf l` -/

/-- `D` is a staircase sum (any length). -/
def InC (D : ℕ) : Prop := ∃ l : List ℕ, l.Pairwise (· ≥ ·) ∧ cOf l = D

/-- `D` is a staircase sum with all exponents `≤ h`. -/
def InCap (h D : ℕ) : Prop := ∃ l : List ℕ, l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, x ≤ h) ∧ cOf l = D

theorem two_pow_le_cOf : ∀ (l : List ℕ) {x : ℕ}, x ∈ l → 2 ^ x ≤ cOf l
  | [], _, hx => by simp at hx
  | h :: t, x, hx => by
    simp only [cOf]
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have h1 := two_pow_le_cOf t hx
      have h2 : cOf t ≤ 3 * cOf t + 2 ^ h :=
        le_trans (Nat.le_mul_of_pos_left _ (by norm_num)) (Nat.le_add_right _ _)
      exact le_trans h1 h2

theorem two_pow_mod_three_ne_zero (a : ℕ) : 2 ^ a % 3 ≠ 0 := by
  intro h0
  have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 3) (Nat.dvd_of_mod_eq_zero h0)
  omega

/-- A non-empty staircase sum is prime to `3`. -/
theorem cOf_mod_three_ne_zero {l : List ℕ} (hl : l ≠ []) : cOf l % 3 ≠ 0 := by
  obtain ⟨g, t, rfl⟩ := List.exists_cons_of_ne_nil hl
  have h4 : 2 ^ g % 3 ≠ 0 := by
    intro h0
    have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 3) (Nat.dvd_of_mod_eq_zero h0)
    omega
  simp only [cOf]; omega

/-- Prepending an exponent `g ≤ h` to a staircase capped at `g`. -/
theorem inCap_step {g h D' : ℕ} (hgh : g ≤ h) (H : InCap g D') : InCap h (3 * D' + 2 ^ g) := by
  obtain ⟨l, hp, hb, he⟩ := H
  refine ⟨g :: l, List.Pairwise.cons (fun x hx => hb x hx) hp, ?_, by simp [cOf, he]⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hgh
  · exact le_trans (hb x hx) hgh

/-! ## Staircases on the odd coordinate -/

/-- `IsStair a h σ` : `σ = Σ_{j=1}^h 2^(j-1) 3^(s_j)` for some `a ≥ s_1 ≥ ⋯ ≥ s_h ≥ 0`
(built from the first term: `σ = 3^(s_1) + 2 σ'` with `σ'` a staircase bounded by `s_1`). -/
inductive IsStair : ℕ → ℕ → ℤ → Prop
  | nil (a : ℕ) : IsStair a 0 0
  | cons {a s h : ℕ} {σ : ℤ} : s ≤ a → IsStair s h σ → IsStair a (h + 1) (3 ^ s + 2 * σ)

theorem three_pow_mod_two (s : ℕ) : (3 : ℤ) ^ s % 2 = 1 :=
  Int.odd_iff.mp (Odd.pow (by decide))

theorem IsStair.parity {a h : ℕ} {σ : ℤ} (hs : IsStair a h σ) :
    (h = 0 ∧ σ = 0) ∨ (0 < h ∧ σ % 2 = 1) := by
  cases hs with
  | nil => left; exact ⟨rfl, rfl⟩
  | @cons _ s _ σ' _ _ =>
    right
    have h3 := three_pow_mod_two s
    refine ⟨Nat.succ_pos _, ?_⟩
    omega

theorem IsStair.bounds {a h : ℕ} {σ : ℤ} (hs : IsStair a h σ) :
    0 ≤ σ ∧ σ ≤ ((2 : ℤ) ^ h - 1) * 3 ^ a := by
  induction hs with
  | nil a => simp
  | @cons a s h σ hsa _ ih =>
    have h3 : (3 : ℤ) ^ s ≤ 3 ^ a := pow_le_pow_right₀ (by norm_num) hsa
    have h3p : (0 : ℤ) < 3 ^ s := by positivity
    have h2 : (1 : ℤ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
    have e : (2 : ℤ) ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
    rw [e]
    constructor
    · linarith [ih.1]
    · have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℤ) ≤ 2 * 2 ^ h - 1)
      nlinarith [ih.2]

/-- **Realisation.** A staircase `σ` with `2^(h+1) ∣ 3^a (2x+1) + σ - 2^h` is a legal forward path
from `x` to the `y` with `2^h (2y+1) = 3^a (2x+1) + σ`. -/
theorem IsStair.realize {a h : ℕ} {σ : ℤ} (hs : IsStair a h σ) : ∀ x : ℕ, 0 < x →
    (2 : ℤ) ^ (h + 1) ∣ 3 ^ a * (2 * (x : ℤ) + 1) + σ - 2 ^ h →
    ∃ y : ℕ, 0 < y ∧ (2 : ℤ) ^ h * (2 * (y : ℤ) + 1) = 3 ^ a * (2 * (x : ℤ) + 1) + σ ∧
      (Reach y → Reach x) := by
  induction hs with
  | nil a =>
    intro x hx _
    have hT := triple_iterate a x
    refine ⟨(fun x => 3 * x + 1)^[a] x, ?_, ?_, fun hr => Reach.of_triple_iterate a x hx hr⟩
    · have : 2 * x + 1 ≤ 3 ^ a * (2 * x + 1) := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    · simp only [pow_zero, one_mul, add_zero]
      exact_mod_cast hT
  | @cons a s h σ hsa hst ih =>
    intro x hx hdiv
    set x' := (fun x => 3 * x + 1)^[a - s] x with hx'
    have hT : 2 * x' + 1 = 3 ^ (a - s) * (2 * x + 1) := triple_iterate (a - s) x
    have hTz : 2 * (x' : ℤ) + 1 = 3 ^ (a - s) * (2 * (x : ℤ) + 1) := by exact_mod_cast hT
    have hpow : (3 : ℤ) ^ a = 3 ^ s * 3 ^ (a - s) := by rw [← pow_add]; congr 1; omega
    have key : 3 ^ a * (2 * (x : ℤ) + 1) + (3 ^ s + 2 * σ) - 2 ^ (h + 1)
        = 2 * (3 ^ s * ((x' : ℤ) + 1) + σ - 2 ^ h) := by
      rw [hpow, mul_assoc, ← hTz, pow_succ]; ring
    rw [key] at hdiv
    have hdiv' : (2 : ℤ) ^ (h + 1) ∣ 3 ^ s * ((x' : ℤ) + 1) + σ - 2 ^ h := by
      have e : (2 : ℤ) ^ (h + 1 + 1) = 2 * 2 ^ (h + 1) := by rw [pow_succ]; ring
      rw [e] at hdiv
      exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hdiv
    have hxle : x ≤ x' := by
      have : 2 * x + 1 ≤ 3 ^ (a - s) * (2 * x + 1) := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    have heven : x' % 2 = 0 := by
      have h2 : (2 : ℤ) ∣ 3 ^ s * ((x' : ℤ) + 1) + σ - 2 ^ h :=
        (dvd_pow_self 2 (Nat.succ_ne_zero h)).trans hdiv'
      have hP : (3 ^ s * ((x' : ℤ) + 1)) % 2 = ((x' : ℤ) + 1) % 2 := by
        rw [Int.mul_emod, three_pow_mod_two]; simp
      generalize 3 ^ s * ((x' : ℤ) + 1) = P at h2 hP
      rcases hst.parity with ⟨rfl, rfl⟩ | ⟨hpos, hσ⟩
      · simp at h2; omega
      · have : (2 : ℤ) ^ h % 2 = 0 := by
          obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
          rw [pow_succ]; simp
        omega
    obtain ⟨x₁, hx₁⟩ : ∃ x₁, x' = 2 * x₁ := ⟨x' / 2, by omega⟩
    have hx₁pos : 0 < x₁ := by omega
    have hc : (2 : ℤ) ^ (h + 1) ∣ 3 ^ s * (2 * (x₁ : ℤ) + 1) + σ - 2 ^ h := by
      have : (2 * (x₁ : ℤ) + 1) = (x' : ℤ) + 1 := by rw [hx₁]; push_cast; ring
      rw [this]; exact hdiv'
    obtain ⟨y, hy0, hyeq, hback⟩ := ih x₁ hx₁pos hc
    refine ⟨y, hy0, ?_, fun hr => ?_⟩
    · have e1 : (2 * (x₁ : ℤ) + 1) = (x' : ℤ) + 1 := by rw [hx₁]; push_cast; ring
      rw [e1] at hyeq
      rw [pow_succ, hpow]
      have : (2 : ℤ) ^ h * 2 * (2 * (y : ℤ) + 1) = 2 * (2 ^ h * (2 * (y : ℤ) + 1)) := by ring
      rw [this, hyeq]
      linear_combination (3 : ℤ) ^ s * hTz
    · apply Reach.of_triple_iterate (a - s) x hx
      apply Reach.of_half heven
      have : x' / 2 = x₁ := by omega
      rw [this]; exact hback hr

/-! ## Staircase covering implies steering, for every starting point -/

/-- `StairCover a h J` : every odd residue mod `2^(h+J+1)` contains a staircase sum with
parameters `(a, h)`.  A statement about one finite set of integers. -/
def StairCover (a h J : ℕ) : Prop :=
  ∀ r : ℤ, r % 2 = 1 → ∃ σ : ℤ, IsStair a h σ ∧ (2 : ℤ) ^ (h + J + 1) ∣ σ - r

/-- **Steering from staircase covering.** If `StairCover a h J` (with `h ≥ 1`), then from every
`x > 0` a legal forward path reaches some `y ≡ t (mod 2^J)` with `y < 3^a (x+1)`. -/
theorem steer_of_stairCover {a h J : ℕ} (hh : 0 < h) (hc : StairCover a h J)
    (x : ℕ) (hx : 0 < x) (t : ℤ) :
    ∃ y : ℕ, 0 < y ∧ y < 3 ^ a * (x + 1) ∧ (2 : ℤ) ^ J ∣ (y : ℤ) - t ∧ (Reach y → Reach x) := by
  set r : ℤ := 2 ^ h * (2 * t + 1) - 3 ^ a * (2 * (x : ℤ) + 1) with hr
  have hr2 : r % 2 = 1 := by
    have h1 : (2 : ℤ) ^ h % 2 = 0 := by
      obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
      rw [pow_succ]; simp
    have h3 := three_pow_mod_two a
    have hA : (2 ^ h * (2 * t + 1)) % 2 = 0 := by rw [Int.mul_emod, h1]; simp
    have hB : (3 ^ a * (2 * (x : ℤ) + 1)) % 2 = 1 := by
      rw [Int.mul_emod, h3]; simp
    omega
  obtain ⟨σ, hσ, k, hk⟩ := hc r hr2
  have hsum : 3 ^ a * (2 * (x : ℤ) + 1) + σ = 2 ^ h * (2 * (t + 2 ^ J * k) + 1) := by
    have e : (2 : ℤ) ^ (h + J + 1) = 2 ^ h * 2 ^ J * 2 := by rw [pow_add, pow_add, pow_one]
    rw [e] at hk
    linear_combination hk
  have hdiv : (2 : ℤ) ^ (h + 1) ∣ 3 ^ a * (2 * (x : ℤ) + 1) + σ - 2 ^ h :=
    ⟨t + 2 ^ J * k, by rw [hsum, pow_succ]; ring⟩
  obtain ⟨y, hy0, hyeq, hback⟩ := hσ.realize x hx hdiv
  have h2pos : (0 : ℤ) < 2 ^ h := by positivity
  have hyt : (y : ℤ) = t + 2 ^ J * k := by
    have : (2 : ℤ) ^ h * (2 * (y : ℤ) + 1) = 2 ^ h * (2 * (t + 2 ^ J * k) + 1) := by
      rw [hyeq, hsum]
    have := mul_left_cancel₀ (ne_of_gt h2pos) this
    linarith
  refine ⟨y, hy0, ?_, ⟨k, by rw [hyt]; ring⟩, hback⟩
  -- size bound
  have hb := hσ.bounds.2
  have h3a : (0 : ℤ) < 3 ^ a := by positivity
  have h1 : (2 : ℤ) ^ h * (2 * (y : ℤ) + 1) ≤ 2 ^ h * (3 ^ a * (2 * (x : ℤ) + 1)) := by
    rw [hyeq]
    have hx0 : (0 : ℤ) ≤ x := by positivity
    have : (1 : ℤ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right this (by positivity : (0 : ℤ) ≤ 3 ^ a * (2 * x))]
  have h2 : 2 * (y : ℤ) + 1 ≤ 3 ^ a * (2 * (x : ℤ) + 1) := le_of_mul_le_mul_left h1 h2pos
  have h4 : (y : ℤ) < 3 ^ a * ((x : ℤ) + 1) := by nlinarith
  exact_mod_cast h4

/-! ## Small arithmetic facts -/

theorem isCoprime_two_pow_three (k : ℕ) : IsCoprime ((2 : ℤ) ^ k) 3 :=
  IsCoprime.pow_left ⟨-1, 1, by norm_num⟩

theorem isCoprime_two_pow_three_pow (k j : ℕ) : IsCoprime ((2 : ℤ) ^ k) (3 ^ j) :=
  IsCoprime.pow_right (isCoprime_two_pow_three k)

/-- A non-increasing list containing `0` ends with `0`. -/
theorem split_zero (l : List ℕ) (hp : l.Pairwise (· ≥ ·)) (h0 : 0 ∈ l) :
    l = l.dropLast ++ [0] := by
  have hne : l ≠ [] := List.ne_nil_of_mem h0
  have hl := (List.dropLast_append_getLast hne).symm
  have hlast : l.getLast hne = 0 := by
    rw [hl] at hp h0
    rw [List.pairwise_append] at hp
    rcases List.mem_append.mp h0 with h0 | h0
    · have := hp.2.2 0 h0 (l.getLast hne) (List.mem_singleton_self _)
      omega
    · exact (List.mem_singleton.mp h0).symm
  conv_lhs => rw [hl, hlast]

end RelaxedCollatz
