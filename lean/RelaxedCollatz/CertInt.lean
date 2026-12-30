import RelaxedCollatz.Certificate

/-!
# Integer certificates

The node inequality of `Certificate.lean` only depends on the node modulo
`3 * M`, and the bounds on the constants are integer inequalities.  So a
certificate is a finite table of natural numbers checked by computation.
-/

namespace RelaxedCollatz

open Finset

theorem le_rpow_of_pow_le {κ r : ℝ} {p q : ℕ} (hq : q ≠ 0) (hκ : 0 ≤ κ) (hr : 0 ≤ r)
    (h : κ ^ q ≤ r ^ p) : κ ≤ r ^ ((p : ℝ) / q) := by
  have h1 : (κ ^ q) ^ ((q : ℝ)⁻¹) = κ := Real.pow_rpow_inv_natCast hκ hq
  have h2 : (r ^ p) ^ ((q : ℝ)⁻¹) = r ^ ((p : ℝ) / q) := by
    rw [← Real.rpow_natCast r p, ← Real.rpow_mul hr, div_eq_mul_inv]
  calc κ = (κ ^ q) ^ ((q : ℝ)⁻¹) := h1.symm
    _ ≤ (r ^ p) ^ ((q : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = r ^ ((p : ℝ) / q) := h2

theorem valid_mod {a N i : ℕ} (h9 : 9 ∣ N) : Valid (a % N) i ↔ Valid a i := by
  have : (2 ^ i * (a % N)) % 9 = (2 ^ i * a) % 9 := by
    rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ h9, ← Nat.mul_mod]
  unfold Valid
  rw [this]

theorem child_mod {a M i : ℕ} (h3 : 3 ∣ M) (hv : Valid a i) :
    child (a % (3 * M)) i % M = child a i % M := by
  have h9 : 9 ∣ 3 * M := by obtain ⟨c, rfl⟩ := h3; exact ⟨c, by ring⟩
  have hv' : Valid (a % (3 * M)) i := (valid_mod h9).mpr hv
  have e1 := child_eq hv.2
  have e2 := child_eq hv'.2
  have hmul : 2 ^ i * a = 2 ^ i * (a % (3 * M)) + 3 * (M * (2 ^ i * (a / (3 * M)))) := by
    conv_lhs => rw [← Nat.mod_add_div a (3 * M)]
    ring
  have key : child a i = child (a % (3 * M)) i + M * (2 ^ i * (a / (3 * M))) := by omega
  rw [key, Nat.add_mul_mod_self_left]

theorem sum_exps (L a : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ exps L a, f i = ∑ j ∈ Finset.range L, if Valid a (j + 1) then f (j + 1) else 0 := by
  have hI : Finset.Icc 1 L = (Finset.range L).image (· + 1) := by
    ext x
    simp only [mem_Icc, mem_image, mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩; omega
  unfold exps
  rw [Finset.sum_filter, hI, Finset.sum_image]
  intro x _ y _ h
  exact Nat.succ_injective h

open Classical in
/-- **Counting from an integer certificate.** -/
theorem count_of_int_cert (L M p q Wmax Kd : ℕ) (W K : ℕ → ℕ)
    (hL : 0 < L) (hq : 0 < q) (hWmax : 0 < Wmax) (hKd : 0 < Kd) (hMpos : 0 < M)
    (h3 : 3 ∣ M)
    (hK : ∀ i, 1 ≤ i → i ≤ L → K i ^ q * 2 ^ (i * p) ≤ 3 ^ p * Kd ^ q)
    (hW : ∀ m, m < M → W m ≤ Wmax)
    (hC : ∀ r, r < 3 * M → r % 3 ≠ 0 → W (r % M) * Kd ≤
      ∑ j ∈ Finset.range L, if Valid r (j + 1) then K (j + 1) * W (child r (j + 1) % M) else 0)
    (P : ℕ → Prop) (hP : ∀ v : List ℕ, ValidW 5 v → P (walkE 5 v)) (X : ℕ) :
    (W (5 % M) : ℝ) / (Wmax * L) * ((X : ℝ) / 5) ^ ((p : ℝ) / q) - 1 / L
      ≤ (((Finset.range (X + 1)).filter (fun n => P n)).card : ℝ) := by
  have h9 : 9 ∣ 3 * M := by obtain ⟨c, rfl⟩ := h3; exact ⟨c, by ring⟩
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hWR : (0 : ℝ) < Wmax := by exact_mod_cast hWmax
  have hKR : (0 : ℝ) < Kd := by exact_mod_cast hKd
  -- the node inequality in `ℕ`, for every node
  have hCnat : ∀ a, Node a → W (a % M) * Kd ≤ ∑ i ∈ exps L a, K i * W (child a i % M) := by
    intro a ha
    have hr := hC (a % (3 * M)) (Nat.mod_lt _ (by omega)) (by
      have := Nat.mod_mod_of_dvd a (Dvd.intro M rfl : 3 ∣ 3 * M)
      have h := ha.2
      omega)
    rw [Nat.mod_mod_of_dvd a (Dvd.intro_left 3 rfl : M ∣ 3 * M)] at hr
    rw [sum_exps]
    refine le_trans hr (le_of_eq (Finset.sum_congr rfl ?_))
    intro j _
    by_cases hv : Valid a (j + 1)
    · rw [if_pos hv, if_pos ((valid_mod h9).mpr hv), child_mod h3 hv]
    · rw [if_neg hv, if_neg (fun h => hv ((valid_mod h9).mp h))]
  have := count_of_certificate (L := L) (M := M) (γ := (p : ℝ) / q)
    (w := fun m => (W (m % M) : ℝ) / (Wmax * L)) (κ := fun i => (K i : ℝ) / Kd)
    hL (by positivity) ?_ ?_ ?_ P hP X
  · simpa [Nat.mod_mod] using this
  · intro i h1 hiL
    refine ⟨by positivity, le_rpow_of_pow_le (by omega) (by positivity) (by positivity) ?_⟩
    have h := hK i h1 hiL
    have hR : ((K i : ℝ)) ^ q * (2 ^ i) ^ p ≤ 3 ^ p * (Kd : ℝ) ^ q := by
      rw [← pow_mul]; exact_mod_cast h
    rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    exact hR
  · intro m
    refine ⟨by positivity, ?_⟩
    have h := hW (m % M) (Nat.mod_lt _ hMpos)
    have hR : (W (m % M) : ℝ) ≤ Wmax := by exact_mod_cast h
    rw [div_le_div_iff₀ (by positivity) hLR]
    nlinarith
  · intro a ha
    have h := hCnat a ha
    have hR : (W (a % M) : ℝ) * Kd ≤ ∑ i ∈ exps L a, (K i : ℝ) * W (child a i % M) := by
      exact_mod_cast h
    have hsum : ∑ i ∈ exps L a, (K i : ℝ) / Kd * ((W (child a i % M % M) : ℝ) / (Wmax * L))
        = (∑ i ∈ exps L a, (K i : ℝ) * W (child a i % M)) / (Kd * (Wmax * L)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Nat.mod_mod, div_mul_div_comm]
    simp only [Nat.mod_mod]
    simp only [Nat.mod_mod] at hsum
    rw [hsum, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hR (by positivity : (0 : ℝ) ≤ Wmax * L)]

end RelaxedCollatz
