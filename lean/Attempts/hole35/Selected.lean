import Attempts.hole35.ReverseSpacing

/-! C-R72 §5. A finite form of the selected-block smoothing estimate and
the passage from summable increments to a positive binary cylinder. -/

namespace RelaxedCollatz.Hole35Light.ReverseWord.Selected
open Finset

noncomputable def slope (d s : ℕ) : ℝ := 2 ^ s / 3 ^ d

theorem slope_pos (d s : ℕ) : 0 < slope d s := by unfold slope; positivity

/-- Count words which contribute at z with the same bit cost and input
residue. The scale Q is arbitrary (we use Q = 2^q). -/
theorem count_residue {S : Finset Word} {z d s r Q : ℕ} {B : ℝ}
    (hB : 0 ≤ B) (y : Word → ℕ)
    (h : ∀ w ∈ S, Fits z w (y w) ∧ w.length = d ∧ bits w = s ∧
      y w % Q = r ∧ (num w : ℝ) ≤ 3 ^ d * B) :
    slope d s * Q * S.card ≤ B + slope d s * Q := by
  have hp := slope_pos d s
  by_cases he : S.Nonempty
  · let f := fun w => y w / Q
    have hy (w) (hw : w ∈ S) : y w = r + Q * f w := by
      rw [← (h w hw).2.2.2.1]
      exact (Nat.mod_add_div _ _).symm
    have heq (w) (hw : w ∈ S) :
        2 ^ s * (r + Q * f w) = 3 ^ d * z + num w := by
      obtain ⟨hwf, hd, hs, _⟩ := h w hw
      unfold Fits at hwf
      rwa [hy w hw, hd, hs] at hwf
    obtain ⟨a, ha, hlo⟩ := S.exists_min_image f he
    obtain ⟨b, hb, hhi⟩ := S.exists_max_image f he
    have hc : S.card ≤ (Icc (f a) (f b)).card := by
      apply card_le_card_of_injOn f
      · exact fun w hw => mem_Icc.mpr ⟨hlo w hw, hhi w hw⟩
      intro v hv w hw eq
      apply numerator_injective ((h v hv).2.1.trans (h w hw).2.1.symm)
        ((h v hv).2.2.1.trans (h w hw).2.2.1.symm)
      apply Nat.add_left_cancel (n := 3 ^ d * z)
      rw [← heq v hv, ← heq w hw, eq]
    rw [Nat.card_Icc] at hc
    have hc' : (S.card : ℝ) + f a ≤ f b + 1 := by
      have := hlo b hb
      exact_mod_cast (show S.card + f a ≤ f b + 1 by omega)
    have hreal (w) (hw : w ∈ S) :
        (2:ℝ) ^ s * (r + (Q:ℝ) * f w) = 3 ^ d * z + num w := by
      exact_mod_cast heq w hw
    have ha' := hreal a ha
    have hb' := hreal b hb
    have hmul := mul_le_mul_of_nonneg_left hc' (show (0:ℝ) ≤ 2 ^ s * Q by positivity)
    unfold slope
    have h3 : (0:ℝ) < 3 ^ d := by positivity
    field_simp
    linarith only [hmul, ha', hb', (h b hb).2.2.2.2, Nat.cast_nonneg (α := ℝ) (num a)]
  · rw [not_nonempty_iff_eq_empty.mp he, card_empty, Nat.cast_zero, mul_zero]
    positivity

/-- Equation (6) at an arbitrary ordinary integer z. S consists of the
contributing words only. The bound uses all allowed costs C, even when
some of those costs do not occur at this particular z. -/
theorem smoothing {S : Finset Word} {C : Finset ℕ} {z d Q : ℕ} {B Ω : ℝ}
    (hB : 0 ≤ B) (hΩ : 0 ≤ Ω) (hQ : 0 < Q) (y : Word → ℕ)
    (h : ∀ w ∈ S, Fits z w (y w) ∧ w.length = d ∧ bits w ∈ C ∧
      (num w : ℝ) ≤ 3 ^ d * B ∧ slope d (bits w) ≤ Ω)
    (u : ℕ → ℝ) :
    |∑ w ∈ S, slope d (bits w) * u (y w % Q)| ≤
      C.card * ((B + Ω * Q) * ((∑ r ∈ range Q, |u r|) / Q)) := by
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← sum_fiberwise_of_maps_to (fun w hw => (h w hw).2.2.1)]
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro s _
  let A := S.filter fun w => bits w = s
  have hres (w) (_ : w ∈ A) : y w % Q ∈ range Q := mem_range.mpr (Nat.mod_lt _ hQ)
  rw [← sum_fiberwise_of_maps_to hres, Finset.sum_div, Finset.mul_sum]
  apply sum_le_sum
  intro r _
  let D := A.filter fun w => y w % Q = r
  have hw (w) (hw : w ∈ D) : w ∈ S ∧ bits w = s ∧ y w % Q = r := by
    simp only [D, A, mem_filter] at hw
    exact ⟨hw.1.1, hw.1.2, hw.2⟩
  have hs : ∑ w ∈ D, |slope d (bits w) * u (y w % Q)| =
      ∑ _w ∈ D, slope d s * |u r| := by
    apply sum_congr rfl
    intro w hmem
    rw [(hw w hmem).2.1, (hw w hmem).2.2, abs_mul, abs_of_pos (slope_pos d s)]
  rw [hs, sum_const, nsmul_eq_mul]
  by_cases he : D.Nonempty
  · have hc := count_residue (S := D) (s := s) (r := r) (Q := Q) (d := d) (z := z)
      hB y (by
        intro w hw'
        obtain ⟨hS, hbits, hr⟩ := hw w hw'
        exact ⟨(h w hS).1, (h w hS).2.1, hbits, hr, (h w hS).2.2.2.1⟩)
    obtain ⟨w, hmem⟩ := he
    have hh := (h w (hw w hmem).1).2.2.2.2
    rw [(hw w hmem).2.1] at hh
    have hb := hc.trans (add_le_add_right (mul_le_mul_of_nonneg_right hh
      (Nat.cast_nonneg Q)) B)
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0:ℝ) < Q)]
    linarith only [mul_le_mul_of_nonneg_right hb (abs_nonneg (u r))]
  · rw [not_nonempty_iff_eq_empty.mp he, card_empty, Nat.cast_zero, zero_mul]
    positivity

#print axioms smoothing

open Filter Topology

/-- A finite cylinder average lifted to q extra bits. -/
noncomputable def avg (g : ℕ → ℝ) (q t a : ℕ) : ℝ :=
  (∑ k ∈ range (2 ^ q), g (a + 2 ^ t * k)) / 2 ^ q

/-- At a late enough retained cut, one entire binary cylinder has high
density uniformly for every subsequent approximation. No completeness
or interchange between different infinite limits is needed. -/
theorem positive_cylinder (g : ℕ → ℕ → ℝ) (q : ℕ → ℕ)
    (hperiod : ∀ j a b, a ≡ b [MOD 2 ^ q j] → g j a = g j b)
    {p : ℝ} (hp : 0 < p)
    (hmass : ∀ᶠ j in atTop, p ≤ avg (g j) (q j) 0 0)
    {e : ℕ → ℝ} (he : Summable e)
    (hinc : ∀ᶠ j in atTop, ∀ a, |g (j + 1) a - g j a| ≤ e j) :
    ∃ Q y : ℕ, 3 ≤ Q ∧ ∀ᶠ j in atTop, ∀ a t : ℕ, a ≡ y [MOD 2 ^ Q] →
      Q ≤ t → p / 2 ≤ avg (g j) (q j) t a := by
  obtain ⟨n, hn⟩ := Metric.cauchySeq_iff.mp
    he.hasSum.tendsto_sum_nat.cauchySeq (p / 2) (by positivity)
  obtain ⟨m, hm⟩ := eventually_atTop.1 hinc
  obtain ⟨i, hi, hin, him⟩ :=
    (hmass.and ((eventually_ge_atTop n).and (eventually_ge_atTop m))).exists
  have hav : ∑ _k ∈ range (2 ^ q i), p ≤ ∑ k ∈ range (2 ^ q i), g i k := by
    unfold avg at hi
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2 ^ q i)] at hi
    simpa [nsmul_eq_mul, mul_comm p] using hi
  obtain ⟨y, _, hy⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr (by positivity)) hav
  let Q := max 3 (q i)
  refine ⟨Q, y, le_max_left _ _, ?_⟩
  filter_upwards [eventually_ge_atTop i] with j hj
  intro a t ha ht
  have hdist : ∑ k ∈ Ico i j, e k < p / 2 := by
    rw [sum_Ico_eq_sub _ hj]
    have hh := hn j (hin.trans hj) i hin
    rw [Real.dist_eq] at hh
    exact (le_abs_self _).trans_lt hh
  unfold avg
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 2 ^ q j)]
  have hh : ∑ _k ∈ range (2 ^ q j), p / 2 ≤
      ∑ k ∈ range (2 ^ q j), g j (a + 2 ^ t * k) := by
    apply sum_le_sum
    intro k _
    let z := a + 2 ^ t * k
    have hz : z ≡ y [MOD 2 ^ Q] := by
      have hd : 2 ^ Q ∣ 2 ^ t * k := dvd_mul_of_dvd_left (pow_dvd_pow 2 ht) _
      unfold Nat.ModEq z
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, add_zero, Nat.mod_mod]
      exact ha
    have hz' := hperiod i z y (hz.of_dvd (pow_dvd_pow 2 (le_max_right _ _)))
    have htel : |g j z - g i z| ≤ ∑ l ∈ Ico i j, e l := by
      rw [← sum_Ico_sub (fun l => g l z) hj]
      apply (abs_sum_le_sum_abs _ _).trans
      exact sum_le_sum fun l hl => hm l (him.trans (mem_Ico.mp hl).1) z
    change p / 2 ≤ g j z
    linarith only [hz', hy, hdist, (abs_le.mp htel).1]
  simpa [nsmul_eq_mul, mul_comm (p / 2)] using hh

#print axioms positive_cylinder

/-- Data for one block increment at a given z. Here R is the modulus
of the signed input u, C indexes the possible bit counts, and K is
a common upper bound for the constants in the three growth estimates.
The last estimate uses power three at precision j². -/
def BlockStep (K B : ℝ) (g : ℕ → ℕ → ℝ) (j z : ℕ) : Prop :=
  ∃ (S : Finset Word) (C : Finset ℕ) (d R : ℕ) (Ω : ℝ)
    (y : Word → ℕ) (u : ℕ → ℝ),
    0 < R ∧ 0 ≤ Ω ∧
    (∀ w ∈ S, Fits z w (y w) ∧ w.length = d ∧ bits w ∈ C ∧
      (num w : ℝ) ≤ 3 ^ d * B ∧ slope d (bits w) ≤ Ω) ∧
    (g (j + 1) z - g j z = ∑ w ∈ S, slope d (bits w) * u (y w % R)) ∧
    (C.card : ℝ) ≤ K * j ^ 3 ∧ B + Ω * R ≤ K ∧
    (∑ r ∈ range R, |u r|) / R ≤ K / (j : ℝ) ^ 6

theorem block_decay {K B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B)
    {g : ℕ → ℕ → ℝ} {j z : ℕ} (hj : 0 < j) (step : BlockStep K B g j z) :
    |g (j + 1) z - g j z| ≤ K ^ 3 * (1 / (j : ℝ) ^ 3) := by
  obtain ⟨S, C, d, R, Ω, y, u, hR, hΩ, h, eq, hc, hd, hu⟩ := step
  rw [eq]
  apply (smoothing hB hΩ hR y h u).trans
  calc
    _ ≤ (K * j ^ 3) * (K * (K / (j : ℝ) ^ 6)) := by gcongr
    _ = _ := by field_simp

/-- A finite version of (7). The mass P j t a need only agree with the
density average for large j at each fixed t and a. In particular it can
come from paths satisfying just the tests before cut j. -/
theorem selected_mass (g : ℕ → ℕ → ℝ) (q : ℕ → ℕ) (P : ℕ → ℕ → ℕ → ℝ)
    (hperiod : ∀ j a b, a ≡ b [MOD 2 ^ q j] → g j a = g j b)
    {p K B : ℝ} (hp : 0 < p) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hmass : ∀ᶠ j in atTop, p ≤ P j 0 0)
    (havg : ∀ t a, ∀ᶠ j in atTop, avg (g j) (q j) t a = 2 ^ t * P j t a)
    (hstep : ∀ᶠ j in atTop, ∀ z, BlockStep K B g j z) :
    ∃ Q y : ℕ, 3 ≤ Q ∧ ∀ a t : ℕ, a ≡ y [MOD 2 ^ Q] → Q ≤ t →
      ∀ᶠ j in atTop, (p / 2) / 2 ^ t ≤ P j t a := by
  have hmean : ∀ᶠ j in atTop, p ≤ avg (g j) (q j) 0 0 := by
    filter_upwards [hmass, havg 0 0] with j hj h
    simpa [h] using hj
  have he := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3)).mul_left (K ^ 3)
  obtain ⟨Q, y, hQ, hlate⟩ := positive_cylinder g q hperiod hp hmean he (by
    filter_upwards [hstep, eventually_gt_atTop 0] with j hs hj
    exact fun a => block_decay hK hB hj (hs a))
  refine ⟨Q, y, hQ, ?_⟩
  intro a t ha ht
  filter_upwards [hlate, havg t a] with j hj h
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 ^ t), mul_comm, ← h]
  exact hj a t ha ht

#print axioms selected_mass
end RelaxedCollatz.Hole35Light.ReverseWord.Selected
