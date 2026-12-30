import RelaxedCollatz.ClosedForm

/-!
# One residue class suffices

If every positive `n` in a single residue class modulo a power of two is
reachable, then every positive integer is reachable.

The proof is forward saturation: from any `x` there is a legal forward path
(triplings `x ↦ 3x + 1`, then two halvings) into the prescribed class.
The number-theoretic input is that powers of `3` fill the classes
`1, 3 mod 8` modulo every power of two.
-/

namespace RelaxedCollatz

/-- Lifting the exponent: `3 ^ (2 ^ (n+1)) = 1 + 2 ^ (n+3) * q` with `q` odd. -/
theorem three_pow_lift (n : ℕ) :
    ∃ q : ℤ, Odd q ∧ (3 : ℤ) ^ (2 ^ (n + 1)) = 1 + 2 ^ (n + 3) * q := by
  induction n with
  | zero => exact ⟨1, odd_one, by norm_num⟩
  | succ n ih =>
    obtain ⟨q, hq, he⟩ := ih
    refine ⟨q + 2 ^ (n + 2) * q ^ 2, ?_, ?_⟩
    · refine hq.add_even ?_
      have h2 : (2 : ℤ) ^ (n + 2) = 2 * 2 ^ (n + 1) := by rw [pow_succ]; ring
      rw [h2, mul_assoc]
      exact even_two_mul _
    · have : (3 : ℤ) ^ (2 ^ (n + 1 + 1)) = ((3 : ℤ) ^ (2 ^ (n + 1))) ^ 2 := by
        rw [← pow_mul, pow_succ 2 (n + 1)]
      rw [this, he]
      ring

/-- Powers of `3` act transitively on the classes `1, 3 mod 8` modulo `2 ^ (n+3)`. -/
theorem three_pow_fill (n : ℕ) : ∀ m u : ℤ, (m % 8 = 1 ∨ m % 8 = 3) → (u % 8 = 1 ∨ u % 8 = 3) →
    ∃ j : ℕ, (2 : ℤ) ^ (n + 3) ∣ 3 ^ j * m - u := by
  induction n with
  | zero =>
    intro m u hm hu
    have h8 : (2 : ℤ) ^ (0 + 3) = 8 := by norm_num
    rw [h8]
    by_cases h : m % 8 = u % 8
    · exact ⟨0, by omega⟩
    · exact ⟨1, by omega⟩
  | succ n ih =>
    intro m u hm hu
    obtain ⟨j, c, hc⟩ := ih m u hm hu
    have hmodd : Odd m := by
      rw [Int.odd_iff]; omega
    rcases Int.even_or_odd c with hce | hco
    · obtain ⟨d, hd⟩ := hce
      refine ⟨j, d, ?_⟩
      rw [hc, hd, pow_succ 2 (n + 3)]; ring
    · obtain ⟨q, hq, he⟩ := three_pow_lift n
      have hodd : Odd (q * (3 ^ j * m)) := hq.mul ((Odd.pow (by decide)).mul hmodd)
      obtain ⟨d, hd⟩ := hco.add_odd hodd
      refine ⟨j + 2 ^ (n + 1), d, ?_⟩
      have h1 : (3 : ℤ) ^ (j + 2 ^ (n + 1)) * m - u
          = (3 ^ j * m - u) + 2 ^ (n + 3) * (q * (3 ^ j * m)) := by
        rw [pow_add, he]; ring
      rw [h1, hc, pow_succ 2 (n + 3)]
      have : c + q * (3 ^ j * m) = d + d := hd
      linear_combination (2 : ℤ) ^ (n + 3) * this

/-- The same with the exponent as large as we like. -/
theorem three_pow_fill_large (n : ℕ) (m u : ℤ) (hm : m % 8 = 1 ∨ m % 8 = 3)
    (hu : u % 8 = 1 ∨ u % 8 = 3) (B : ℕ) :
    ∃ j : ℕ, B ≤ j ∧ (2 : ℤ) ^ (n + 3) ∣ 3 ^ j * m - u := by
  obtain ⟨j, hj⟩ := three_pow_fill n m u hm hu
  obtain ⟨q, _, he⟩ := three_pow_lift n
  refine ⟨j + 2 ^ (n + 1) * B, ?_, ?_⟩
  · have : B ≤ 2 ^ (n + 1) * B := Nat.le_mul_of_pos_left B (by positivity)
    omega
  · have h1 : (2 : ℤ) ^ (n + 3) ∣ (3 : ℤ) ^ (2 ^ (n + 1)) - 1 := ⟨q, by rw [he]; ring⟩
    have h2 : (2 : ℤ) ^ (n + 3) ∣ ((3 : ℤ) ^ (2 ^ (n + 1))) ^ B - 1 := by
      have := sub_dvd_pow_sub_pow ((3 : ℤ) ^ (2 ^ (n + 1))) 1 B
      rw [one_pow] at this
      exact h1.trans this
    have h3 : (3 : ℤ) ^ (j + 2 ^ (n + 1) * B) * m - u
        = (3 ^ j * m - u) + 3 ^ j * m * (((3 : ℤ) ^ (2 ^ (n + 1))) ^ B - 1) := by
      rw [pow_add, pow_mul]; ring
    rw [h3]
    exact dvd_add hj (Dvd.dvd.mul_left h2 _)

/-- Step 0: from any positive `x` a legal forward path leads to a positive
`x₁ ≡ 0, 1 mod 4`. -/
theorem to_good_class (x : ℕ) (hx : 0 < x) :
    ∃ x₁ : ℕ, 0 < x₁ ∧ (x₁ % 4 = 0 ∨ x₁ % 4 = 1) ∧ (Reach x₁ → Reach x) := by
  have h8 : x % 8 < 8 := Nat.mod_lt _ (by norm_num)
  by_cases h01 : x % 4 = 0 ∨ x % 4 = 1
  · exact ⟨x, hx, h01, id⟩
  · rcases (by omega : x % 8 = 2 ∨ x % 8 = 6 ∨ x % 8 = 3 ∨ x % 8 = 7) with h | h | h | h
    · -- one halving
      refine ⟨x / 2, by omega, by omega, fun hr => ?_⟩
      exact Reach.of_half (by omega) hr
    · -- two triplings, one halving
      refine ⟨(3 * (3 * x + 1) + 1) / 2, by omega, by omega, fun hr => ?_⟩
      exact Reach.third hx (Reach.third (by omega) (Reach.of_half (by omega) hr))
    · -- one tripling, one halving
      refine ⟨(3 * x + 1) / 2, by omega, by omega, fun hr => ?_⟩
      exact Reach.third hx (Reach.of_half (by omega) hr)
    · -- three triplings, one halving
      refine ⟨(3 * (3 * (3 * x + 1) + 1) + 1) / 2, by omega, by omega, fun hr => ?_⟩
      exact Reach.third hx (Reach.third (by omega) (Reach.third (by omega)
        (Reach.of_half (by omega) hr)))

/-- Forward saturation: from any positive `x` a legal forward path leads into
any prescribed class `t mod 2 ^ J`, at a point as large as we like. -/
theorem forward_saturation (x : ℕ) (hx : 0 < x) (J : ℕ) (t : ℤ) (B : ℕ) :
    ∃ y : ℕ, B < y ∧ (2 : ℤ) ^ J ∣ (y : ℤ) - t ∧ (Reach y → Reach x) := by
  obtain ⟨x₁, hx₁, hcls, hback⟩ := to_good_class x hx
  have hm : ((2 * x₁ + 1 : ℕ) : ℤ) % 8 = 1 ∨ ((2 * x₁ + 1 : ℕ) : ℤ) % 8 = 3 := by omega
  have hu : (1 + 8 * t) % 8 = 1 ∨ (1 + 8 * t) % 8 = 3 := by omega
  obtain ⟨j, hjB, w, hw⟩ := three_pow_fill_large J _ _ hm hu (8 * B + 8)
  set T := (fun x => 3 * x + 1)^[j] x₁ with hT
  have hTi : 2 * T + 1 = 3 ^ j * (2 * x₁ + 1) := triple_iterate j x₁
  have hTz : (2 : ℤ) * (T : ℤ) + 1 = 3 ^ j * ((2 * x₁ + 1 : ℕ) : ℤ) := by
    exact_mod_cast hTi
  -- `T = 4 t + 2^(J+2) w`
  have hT4 : (T : ℤ) = 4 * (t + 2 ^ J * w) := by
    have h2 : (2 : ℤ) * T = 2 * (4 * (t + 2 ^ J * w)) := by
      have : (2 : ℤ) ^ (J + 3) = 8 * 2 ^ J := by rw [pow_add]; ring
      linear_combination hTz + hw - w * this
    linarith
  have hTbig : 4 * B + 4 ≤ T := by
    have h1 : j < 3 ^ j := Nat.lt_pow_self (by norm_num)
    have h2 : 3 ^ j ≤ 3 ^ j * (2 * x₁ + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hTmod : T % 4 = 0 := by omega
  refine ⟨T / 4, by omega, ?_, fun hr => ?_⟩
  · refine ⟨w, ?_⟩
    have : ((T / 4 : ℕ) : ℤ) = t + 2 ^ J * w := by
      have h4 : (T : ℤ) = 4 * ((T / 4 : ℕ) : ℤ) := by
        have : T = 4 * (T / 4) := by omega
        exact_mod_cast this
      linarith
    rw [this]; ring
  · apply hback
    apply Reach.of_triple_iterate j x₁ hx₁
    have h1 : Reach (T / 2) := Reach.of_half (by omega) (by
      have : T / 2 / 2 = T / 4 := by omega
      rw [this]; exact hr)
    exact Reach.of_half (by omega) h1

/-- **Rigidity.** If one positive integer is unreachable, then every residue
class modulo every power of two contains arbitrarily large unreachable numbers. -/
theorem unreachable_in_every_class {x : ℕ} (hx : 0 < x) (hnr : ¬ Reach x)
    (J : ℕ) (t : ℤ) (B : ℕ) :
    ∃ y : ℕ, B < y ∧ (2 : ℤ) ^ J ∣ (y : ℤ) - t ∧ ¬ Reach y := by
  obtain ⟨y, hy, hd, hback⟩ := forward_saturation x hx J t B
  exact ⟨y, hy, hd, fun h => hnr (hback h)⟩

/-- **One residue class suffices, up to finitely many exceptions.** If every
`n > B` with `n ≡ t mod 2 ^ J` is reachable then every positive integer is. -/
theorem relaxedCoverage_of_class_cofinite (J : ℕ) (t : ℤ) (B : ℕ)
    (h : ∀ n : ℕ, B < n → (2 : ℤ) ^ J ∣ (n : ℤ) - t → Reach n) : RelaxedCoverage := by
  intro x hx
  obtain ⟨y, hy, hdvd, hback⟩ := forward_saturation x hx J t B
  exact hback (h y hy hdvd)

/-- **One residue class suffices.** If every positive `n ≡ t mod 2 ^ J` is
reachable then every positive integer is reachable. -/
theorem relaxedCoverage_of_class (J : ℕ) (t : ℤ)
    (h : ∀ n : ℕ, 0 < n → (2 : ℤ) ^ J ∣ (n : ℤ) - t → Reach n) : RelaxedCoverage :=
  relaxedCoverage_of_class_cofinite J t 0 h

/-- The special case used in the project: the class `n ≡ 5 mod 8`. -/
theorem relaxedCoverage_of_five_mod_eight
    (h : ∀ n : ℕ, n % 8 = 5 → Reach n) : RelaxedCoverage := by
  refine relaxedCoverage_of_class 3 5 (fun n _ hd => h n ?_)
  have h8 : (2 : ℤ) ^ 3 = 8 := by norm_num
  rw [h8] at hd
  omega

/-- The reduction is an equivalence. -/
theorem relaxedCoverage_iff_five_mod_eight :
    RelaxedCoverage ↔ ∀ n : ℕ, n % 8 = 5 → Reach n :=
  ⟨fun h n hn => h n (by omega), relaxedCoverage_of_five_mod_eight⟩

end RelaxedCollatz
