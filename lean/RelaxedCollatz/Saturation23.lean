import RelaxedCollatz.ClassTheorem

/-!
# Forward saturation modulo `2 ^ J * 3 ^ K`

From any positive `x` a legal forward path leads into any class
`t mod 2 ^ J` and `t mod 3 ^ K` simultaneously, provided `3 ∤ t`.
Hence a single unreachable number forces unreachable numbers in every such
class, and one such class (up to finitely many exceptions) suffices.

Extra input: powers of `2` fill the units modulo every power of `3`.
-/

namespace RelaxedCollatz

theorem mul_mod_three_ne {a b : ℤ} (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0) : (a * b) % 3 ≠ 0 := by
  rcases (by omega : a % 3 = 1 ∨ a % 3 = 2) with h | h <;>
  rcases (by omega : b % 3 = 1 ∨ b % 3 = 2) with h' | h' <;>
  simp [Int.mul_emod, h, h']

theorem two_pow_mod_three_ne (s : ℕ) : ((2 : ℤ) ^ s) % 3 ≠ 0 := by
  induction s with
  | zero => norm_num
  | succ s ih => rw [pow_succ]; exact mul_mod_three_ne ih (by norm_num)

/-- `2 ^ (2 * 3 ^ K) = 1 + 3 ^ (K+1) * q` with `3 ∤ q`. -/
theorem two_pow_lift (K : ℕ) :
    ∃ q : ℤ, q % 3 ≠ 0 ∧ (2 : ℤ) ^ (2 * 3 ^ K) = 1 + 3 ^ (K + 1) * q := by
  induction K with
  | zero => exact ⟨1, by norm_num, by norm_num⟩
  | succ K ih =>
    obtain ⟨q, hq, he⟩ := ih
    refine ⟨q + 3 * (3 ^ K * q ^ 2 + 3 ^ (2 * K) * q ^ 3), by omega, ?_⟩
    have : (2 : ℤ) ^ (2 * 3 ^ (K + 1)) = ((2 : ℤ) ^ (2 * 3 ^ K)) ^ 3 := by
      rw [← pow_mul]; congr 1; ring
    rw [this, he]
    ring

/-- Powers of `2` fill the units modulo `3 ^ (K+1)`. -/
theorem two_pow_fill (K : ℕ) : ∀ u : ℤ, u % 3 ≠ 0 →
    ∃ s : ℕ, (3 : ℤ) ^ (K + 1) ∣ 2 ^ s * u + 1 := by
  induction K with
  | zero =>
    intro u hu
    rcases (by omega : u % 3 = 1 ∨ u % 3 = 2) with h | h
    · refine ⟨1, ?_⟩
      norm_num
      omega
    · refine ⟨0, ?_⟩
      norm_num
      omega
  | succ K ih =>
    intro u hu
    obtain ⟨s, c, hc⟩ := ih u hu
    obtain ⟨q, hq, he⟩ := two_pow_lift K
    have hv : (q * (2 ^ s * u)) % 3 ≠ 0 :=
      mul_mod_three_ne hq (mul_mod_three_ne (two_pow_mod_three_ne s) hu)
    by_cases h0 : c % 3 = 0
    · refine ⟨s, c / 3, ?_⟩
      have h3 : c = 3 * (c / 3) := by omega
      rw [hc]
      linear_combination (3 : ℤ) ^ (K + 1) * h3
    · by_cases h1 : (c + q * (2 ^ s * u)) % 3 = 0
      · refine ⟨s + 2 * 3 ^ K, (c + q * (2 ^ s * u)) / 3, ?_⟩
        have h3 : c + q * (2 ^ s * u) = 3 * ((c + q * (2 ^ s * u)) / 3) := by omega
        rw [pow_add, he]
        linear_combination hc + (3 : ℤ) ^ (K + 1) * h3
      · have h2 : (c + 2 * (q * (2 ^ s * u))) % 3 = 0 := by
          rcases (by omega : c % 3 = 1 ∨ c % 3 = 2) with hc3 | hc3 <;>
          rcases (by omega : (q * (2 ^ s * u)) % 3 = 1 ∨ (q * (2 ^ s * u)) % 3 = 2)
            with hv3 | hv3 <;> omega
        refine ⟨s + 2 * 3 ^ K + 2 * 3 ^ K,
          (c + 2 * (q * (2 ^ s * u))) / 3 + 3 ^ K * q * (q * (2 ^ s * u)), ?_⟩
        have h3 : c + 2 * (q * (2 ^ s * u))
            = 3 * ((c + 2 * (q * (2 ^ s * u))) / 3) := by omega
        rw [pow_add, pow_add, he]
        linear_combination hc + (3 : ℤ) ^ (K + 1) * h3

/-- The same with the exponent at least `3`. -/
theorem two_pow_fill_large (K : ℕ) (u : ℤ) (hu : u % 3 ≠ 0) :
    ∃ s : ℕ, 3 ≤ s ∧ (3 : ℤ) ^ (K + 1) ∣ 2 ^ s * u + 1 := by
  obtain ⟨s, hs⟩ := two_pow_fill K u hu
  obtain ⟨q, _, he⟩ := two_pow_lift K
  refine ⟨s + 2 * 3 ^ K * 3, ?_, ?_⟩
  · have : 0 < 3 ^ K := by positivity
    omega
  · have h1 : (3 : ℤ) ^ (K + 1) ∣ (2 : ℤ) ^ (2 * 3 ^ K) - 1 := ⟨q, by rw [he]; ring⟩
    have h2 : (3 : ℤ) ^ (K + 1) ∣ ((2 : ℤ) ^ (2 * 3 ^ K)) ^ 3 - 1 := by
      have := sub_dvd_pow_sub_pow ((2 : ℤ) ^ (2 * 3 ^ K)) 1 3
      rw [one_pow] at this
      exact h1.trans this
    have h3 : (2 : ℤ) ^ (s + 2 * 3 ^ K * 3) * u + 1
        = (2 ^ s * u + 1) + 2 ^ s * u * (((2 : ℤ) ^ (2 * 3 ^ K)) ^ 3 - 1) := by
      rw [pow_add, pow_mul]; ring
    rw [h3]
    exact dvd_add hs (Dvd.dvd.mul_left h2 _)

/-- Forward saturation modulo `2 ^ J` and `3 ^ K` at once (`3 ∤ t`). -/
theorem forward_saturation23 (x : ℕ) (hx : 0 < x) (J K : ℕ) (t : ℤ) (ht : t % 3 ≠ 0) (B : ℕ) :
    ∃ y : ℕ, B < y ∧ (2 : ℤ) ^ J ∣ (y : ℤ) - t ∧ (3 : ℤ) ^ K ∣ (y : ℤ) - t ∧
      (Reach y → Reach x) := by
  cases K with
  | zero =>
    obtain ⟨y, hy, hd, hb⟩ := forward_saturation x hx J t B
    exact ⟨y, hy, hd, by simp, hb⟩
  | succ K =>
    obtain ⟨x₁, hx₁, hcls, hback⟩ := to_good_class x hx
    obtain ⟨s, hs3, hs⟩ := two_pow_fill_large K t ht
    obtain ⟨r, rfl⟩ : ∃ r, s = r + 3 := ⟨s - 3, by omega⟩
    have hm : ((2 * x₁ + 1 : ℕ) : ℤ) % 8 = 1 ∨ ((2 * x₁ + 1 : ℕ) : ℤ) % 8 = 3 := by omega
    have hu : (1 + 2 ^ (r + 3) * t) % 8 = 1 ∨ (1 + 2 ^ (r + 3) * t) % 8 = 3 := by
      have e : (2 : ℤ) ^ (r + 3) * t = 8 * (2 ^ r * t) := by ring
      rw [e]; omega
    obtain ⟨j, hjB, w, hw⟩ :=
      three_pow_fill_large (r + J) _ _ hm hu (2 * (2 ^ (r + 2) * (B + 1)) + (K + 1))
    set T := (fun x => 3 * x + 1)^[j] x₁ with hT
    have hTi : 2 * T + 1 = 3 ^ j * (2 * x₁ + 1) := triple_iterate j x₁
    have hTz : (2 : ℤ) * (T : ℤ) + 1 = 3 ^ j * ((2 * x₁ + 1 : ℕ) : ℤ) := by
      exact_mod_cast hTi
    -- `T = 2^(r+2) * (t + 2^J w)`
    have hTY : (T : ℤ) = 2 ^ (r + 2) * (t + 2 ^ J * w) := by
      have h2 : (2 : ℤ) * T = 2 * (2 ^ (r + 2) * (t + 2 ^ J * w)) := by
        have e1 : (2 : ℤ) ^ (r + J + 3) = 2 * 2 ^ (r + 2) * 2 ^ J := by
          rw [pow_add, pow_add, pow_add]; ring
        have e2 : (2 : ℤ) ^ (r + 3) = 2 * 2 ^ (r + 2) := by rw [pow_succ]; ring
        linear_combination hTz + hw - w * e1 - t * e2
      linarith
    have hYnn : 0 ≤ t + 2 ^ J * w := by
      by_contra hneg
      rw [not_le] at hneg
      have hQ : (0 : ℤ) < 2 ^ (r + 2) := by positivity
      have : (2 : ℤ) ^ (r + 2) * (t + 2 ^ J * w) < 0 := mul_neg_of_pos_of_neg hQ hneg
      have hTnn : (0 : ℤ) ≤ T := Int.natCast_nonneg T
      linarith
    obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le hYnn
    have hTy : T = 2 ^ (r + 2) * y := by
      have : (T : ℤ) = ((2 ^ (r + 2) * y : ℕ) : ℤ) := by rw [hTY, hy]; push_cast; ring
      exact_mod_cast this
    have hyB : B < y := by
      have h1 : j < 3 ^ j := Nat.lt_pow_self (by norm_num)
      have h2 : 3 ^ j ≤ 3 ^ j * (2 * x₁ + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have h3 : 2 ^ (r + 2) * (B + 1) ≤ 2 ^ (r + 2) * y := by omega
      have := Nat.le_of_mul_le_mul_left h3 (by positivity)
      omega
    refine ⟨y, hyB, ⟨w, by rw [← hy]; ring⟩, ?_, fun hr => ?_⟩
    · -- the `3`-part
      have a2 : (3 : ℤ) ^ (K + 1) ∣ 3 ^ j * ((2 * x₁ + 1 : ℕ) : ℤ) :=
        Dvd.dvd.mul_right (pow_dvd_pow 3 (by omega)) _
      have key : (2 : ℤ) ^ (r + 3) * ((y : ℤ) - t)
          = 3 ^ j * ((2 * x₁ + 1 : ℕ) : ℤ) - (2 ^ (r + 3) * t + 1) := by
        have e2 : (2 : ℤ) ^ (r + 3) = 2 * 2 ^ (r + 2) := by rw [pow_succ]; ring
        have hTyz : (T : ℤ) = 2 ^ (r + 2) * (y : ℤ) := by rw [hTY, hy]
        linear_combination ((y : ℤ) - t) * e2 - 2 * hTyz + hTz
      have hdvd : (3 : ℤ) ^ (K + 1) ∣ 2 ^ (r + 3) * ((y : ℤ) - t) := by
        rw [key]; exact dvd_sub a2 hs
      have hcop : IsCoprime ((3 : ℤ) ^ (K + 1)) ((2 : ℤ) ^ (r + 3)) :=
        IsCoprime.pow ⟨1, -1, by norm_num⟩
      exact hcop.dvd_of_dvd_mul_left hdvd
    · apply hback
      apply Reach.of_triple_iterate j x₁ hx₁
      change Reach T
      rw [hTy]
      exact hr.two_pow_mul (r + 2)

/-- **Rigidity modulo `2 ^ J * 3 ^ K`.** If one positive integer is unreachable,
every class `t` (with `3 ∤ t`) modulo `2 ^ J` and `3 ^ K` contains arbitrarily
large unreachable numbers. -/
theorem unreachable_in_every_class23 {x : ℕ} (hx : 0 < x) (hnr : ¬ Reach x)
    (J K : ℕ) (t : ℤ) (ht : t % 3 ≠ 0) (B : ℕ) :
    ∃ y : ℕ, B < y ∧ (2 : ℤ) ^ J ∣ (y : ℤ) - t ∧ (3 : ℤ) ^ K ∣ (y : ℤ) - t ∧ ¬ Reach y := by
  obtain ⟨y, hy, h2, h3, hback⟩ := forward_saturation23 x hx J K t ht B
  exact ⟨y, hy, h2, h3, fun h => hnr (hback h)⟩

/-- **One class modulo `2 ^ J * 3 ^ K` suffices, up to finitely many exceptions.** -/
theorem relaxedCoverage_of_class23 (J K : ℕ) (t : ℤ) (ht : t % 3 ≠ 0) (B : ℕ)
    (h : ∀ n : ℕ, B < n → (2 : ℤ) ^ J ∣ (n : ℤ) - t → (3 : ℤ) ^ K ∣ (n : ℤ) - t → Reach n) :
    RelaxedCoverage := by
  intro x hx
  obtain ⟨y, hy, h2, h3, hback⟩ := forward_saturation23 x hx J K t ht B
  exact hback (h y hy h2 h3)

end RelaxedCollatz
