import Attempts.hole35.PositiveJoinCount

/-! Common clocks and translated paths for C-R69. -/
namespace RelaxedCollatz.Hole35Light

/-- Translating a path by a multiple of its full dyadic denominator
translates the other end by the corresponding power of three. -/
theorem translate_steps {x y a h : ℕ} (path : Steps x y a h) (t : ℕ) :
    Steps (x + 2 ^ h * t) (y + 3 ^ a * t) a h := by
  obtain ⟨e, hl, hp, hb, hw⟩ := steps_staircase path
  have eq : 3 ^ e.length * (x + 2 ^ h * t) + cOf e = 2 ^ h * (y + 3 ^ a * t) := by
    rw [hl]
    calc
      _ = (3 ^ a * x + cOf e) + 2 ^ h * (3 ^ a * t) := by ring
      _ = _ := by rw [hw]; ring
  simpa only [hl] using staircase_steps e hp _ _ _ hb eq

/-- A common suffix and equal-count prefixes need not have been chosen
in a particular way. A compatible insertion suffices. -/
theorem insert_tripling_block {x y w a h m n L t : ℕ}
    (pre : Steps x y a h) (post : Steps y w m n)
    (shift : 3 ^ L * (2 * y + 1) = 2 * (y + 2 ^ n * t) + 1) :
    Steps x (w + 3 ^ m * t) (a + L + m) (h + n) := by
  have block : ∀ (j u : ℕ), Steps u (3 ^ j * u + Bq j) j 0 := by
    intro j
    induction j with
    | zero => intro u; simp only [pow_zero, one_mul, Bq, add_zero]; exact Steps.refl _
    | succ j ih =>
      intro u
      have step : Steps (3 ^ j * u + Bq j) (3 * (3 ^ j * u + Bq j) + 1) 1 0 :=
        .triple (.refl _)
      have hw := (ih u).trans step
      have ee : 3 * (3 ^ j * u + Bq j) + 1 = 3 ^ (j + 1) * u + Bq (j + 1) := by
        rw [pow_succ, Bq]; ring
      rw [ee] at hw
      exact hw
  have ins := block L y
  have ee : 3 ^ L * y + Bq L = y + 2 ^ n * t := by
    have e : 3 ^ L * (2 * y + 1) = 2 * (3 ^ L * y) + 3 ^ L := by ring
    have := two_Bq L
    omega
  rw [ee] at ins
  exact (pre.trans ins).trans (translate_steps post t)

/-- Reverse insertion is a doubling block when read from the other end. -/
theorem insert_halving_block {x y w a h m n L t : ℕ}
    (pre : Steps x y a h) (post : Steps y w m n)
    (shift : 2 ^ L * y = y + 3 ^ a * t) :
    Steps (x + 2 ^ h * t) w (a + m) (h + L + n) := by
  have ins := steps_halve L y
  rw [shift] at ins
  exact ((translate_steps pre t).trans ins).trans post

/-- A forbidden arithmetic progression of pairs forces missing staircase
values at *every* compatible clock. The affine relation is in natural
numbers and admits either orientation of the common difference. -/
theorem frozen_progression {v q p r a h k : ℕ} (hk : 0 < k)
    (forbidden : ∀ i < k, ¬ Fwd (v + i * p) (q + i * r))
    (order : ∀ i < k, q + i * r ≤ v + i * p)
    (lower : ∀ i < k, 3 ^ a * (v + i * p) + Bq a < 2 ^ h * (q + i * r))
    (upper : ∀ i < k, 2 ^ h * (q + i * r) < 3 ^ a * (v + i * p) + 2 * Bq a) :
    ∃ z : ℕ → ℕ, ∀ i < k,
      0 < z i ∧ z i < Bq a ∧ (¬ ∃ c, InA c (z i)) ∧
      z i + i * (3 ^ a * p) = z 0 + i * (2 ^ h * r) := by
  let z (i : ℕ) := 2 ^ h * (q + i * r) - (3 ^ a * (v + i * p) + Bq a)
  have eq : ∀ i < k, 3 ^ a * (v + i * p) + (z i + Bq a) = 2 ^ h * (q + i * r) := by
    intro i hi
    have := lower i hi
    unfold z
    omega
  refine ⟨z, ?_⟩
  intro i hi
  have e := eq i hi
  have lo := lower i hi
  have up := upper i hi
  have hb := two_Bq a
  refine ⟨by omega, by omega, forbidden_band (order i hi) (forbidden i hi) e (by omega), ?_⟩
  have e0 := eq 0 hk
  simp only [zero_mul, add_zero] at e0
  have e1 : 3 ^ a * (v + i * p) = 3 ^ a * v + i * (3 ^ a * p) := by ring
  have e2 : 2 ^ h * (q + i * r) = 2 ^ h * q + i * (2 ^ h * r) := by ring
  omega


open Filter Topology

/-- Strict interior inequalities at a real ratio give the finite caps
eventually along every approaching clock sequence. -/
theorem eventual_caps {v q : ℕ} {a h : ℕ → ℕ} {ρ : ℝ}
    (grow : Tendsto a atTop atTop)
    (ratio : Tendsto (fun j => (2 : ℝ) ^ (h j) / 3 ^ (a j)) atTop (𝓝 ρ))
    (lo : (v : ℝ) + 1 / 2 < ρ * q) (hi : ρ * q < (v : ℝ) + 1) :
    ∀ᶠ j in atTop, 3 ^ (a j) * v + Bq (a j) < 2 ^ (h j) * q ∧
      2 ^ (h j) * q < 3 ^ (a j) * v + 2 * Bq (a j) := by
  have decay : Tendsto (fun j => 1 / (3 : ℝ) ^ (a j)) atTop (𝓝 0) := by
    simp only [one_div]
    have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)
    exact (ht.comp grow).inv_tendsto_atTop
  have prod := ratio.mul_const (q : ℝ)
  have sum := prod.add decay
  rw [add_zero] at sum
  filter_upwards [prod.eventually (lt_mem_nhds lo), sum.eventually (gt_mem_nhds hi)] with j hl hu
  change (v : ℝ) + 1 / 2 < (2 : ℝ) ^ (h j) / 3 ^ (a j) * q at hl
  change (2 : ℝ) ^ (h j) / 3 ^ (a j) * q + 1 / 3 ^ (a j) < (v : ℝ) + 1 at hu
  rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at hl
  rw [div_mul_eq_mul_div, ← add_div, div_lt_iff₀ (by positivity)] at hu
  have hb : (2 : ℝ) * Bq (a j) + 1 = 3 ^ (a j) := by exact_mod_cast two_Bq (a j)
  constructor
  · have he : (3 : ℝ) ^ (a j) * v + Bq (a j) < 2 ^ (h j) * q := by linarith
    exact_mod_cast he
  · have he : (2 : ℝ) ^ (h j) * q < 3 ^ (a j) * v + 2 * Bq (a j) := by linarith
    exact_mod_cast he

theorem limiting_progression {v q p r k : ℕ} (hk : 0 < k)
    {a h : ℕ → ℕ} {ρ : ℝ} (large : 1 < ρ)
    (grow : Tendsto a atTop atTop)
    (ratio : Tendsto (fun j => (2 : ℝ) ^ (h j) / 3 ^ (a j)) atTop (𝓝 ρ))
    (forbidden : ∀ i < k, ¬ Fwd (v + i * p) (q + i * r))
    (lo : ∀ i < k, ((v + i * p : ℕ) : ℝ) + 1 / 2 < ρ * ((q + i * r : ℕ) : ℝ))
    (hi : ∀ i < k, ρ * ((q + i * r : ℕ) : ℝ) < ((v + i * p : ℕ) : ℝ) + 1) :
    ∀ᶠ j in atTop, ∃ z : ℕ → ℕ, ∀ i < k,
      0 < z i ∧ z i < Bq (a j) ∧ (¬ ∃ c, InA c (z i)) ∧
      z i + i * (3 ^ (a j) * p) = z 0 + i * (2 ^ (h j) * r) := by
  have order : ∀ i < k, q + i * r ≤ v + i * p := by
    intro i hi'
    have h1 := hi i hi'
    have h2 := mul_le_mul_of_nonneg_right large.le (Nat.cast_nonneg (α := ℝ) (q + i * r))
    have h3 : ((q + i * r : ℕ) : ℝ) < ((v + i * p : ℕ) : ℝ) + 1 := by linarith
    have h4 : q + i * r < (v + i * p) + 1 := by exact_mod_cast h3
    omega
  have all := Filter.eventually_all.mpr (fun i : Fin k =>
    eventual_caps grow ratio (lo i i.isLt) (hi i i.isLt))
  filter_upwards [all] with j hj
  exact frozen_progression hk forbidden order
    (fun i hi' => (hj ⟨i, hi'⟩).1) (fun i hi' => (hj ⟨i, hi'⟩).2)

theorem limiting_proper_progression {v q p r k : ℕ} (hk : 0 < k)
    {a h : ℕ → ℕ} {ρ : ℝ} (large : 1 < ρ)
    (grow : Tendsto a atTop atTop)
    (ratio : Tendsto (fun j => (2 : ℝ) ^ (h j) / 3 ^ (a j)) atTop (𝓝 ρ))
    (sep : ρ * r ≠ (p : ℝ))
    (forbidden : ∀ i < k, ¬ Fwd (v + i * p) (q + i * r))
    (lo : ∀ i < k, ((v + i * p : ℕ) : ℝ) + 1 / 2 < ρ * ((q + i * r : ℕ) : ℝ))
    (hi : ∀ i < k, ρ * ((q + i * r : ℕ) : ℝ) < ((v + i * p : ℕ) : ℝ) + 1) :
    ∀ᶠ j in atTop,
      |ρ * r - p| / 2 * 3 ^ (a j) < |(2 : ℝ) ^ (h j) * r - 3 ^ (a j) * p| ∧
      ∃ z : ℕ → ℕ, Set.InjOn z (Set.Iio k) ∧ ∀ i < k,
        0 < z i ∧ z i < Bq (a j) ∧ (¬ ∃ c, InA c (z i)) ∧
        z i + i * (3 ^ (a j) * p) = z 0 + i * (2 ^ (h j) * r) := by
  have ha := ((ratio.mul_const (r : ℝ)).sub_const (p : ℝ)).abs
  have pos : 0 < |ρ * r - p| := abs_pos.mpr (sub_ne_zero.mpr sep)
  have half := half_lt_self pos
  filter_upwards [limiting_progression hk large grow ratio forbidden lo hi,
    ha.eventually (lt_mem_nhds half)] with j hprog hsep
  obtain ⟨z, hz⟩ := hprog
  have hp : 0 < (3 : ℝ) ^ (a j) := by positivity
  change |ρ * r - p| / 2 < |(2 : ℝ) ^ (h j) / 3 ^ (a j) * r - p| at hsep
  rw [div_mul_eq_mul_div, div_sub' hp.ne', abs_div, abs_of_pos hp,
    lt_div_iff₀ hp] at hsep
  have gap : |ρ * r - p| / 2 * 3 ^ (a j) <
      |(2 : ℝ) ^ (h j) * r - 3 ^ (a j) * p| := by
    exact hsep
  refine ⟨gap, z, ?_, hz⟩
  intro i hi l hl eq
  have e1 := (hz i hi).2.2.2
  have e2 := (hz l hl).2.2.2
  rw [eq] at e1
  have e3 : (i : ℝ) * (3 ^ (a j) * (p : ℝ)) + l * (2 ^ (h j) * (r : ℝ)) =
      l * (3 ^ (a j) * (p : ℝ)) + i * (2 ^ (h j) * (r : ℝ)) := by
    exact_mod_cast (show i * (3 ^ (a j) * p) + l * (2 ^ (h j) * r) =
      l * (3 ^ (a j) * p) + i * (2 ^ (h j) * r) by omega)
  have ez : ((i : ℝ) - l) * (2 ^ (h j) * (r : ℝ) - 3 ^ (a j) * p) = 0 := by
    linarith
  have ne := abs_pos.mp (lt_trans (by positivity) gap)
  have eql := sub_eq_zero.mp ((mul_eq_zero.mp ez).resolve_right ne)
  exact_mod_cast eql

#print axioms limiting_proper_progression
#print axioms limiting_progression
#print axioms translate_steps
#print axioms insert_tripling_block
#print axioms insert_halving_block
#print axioms frozen_progression
end RelaxedCollatz.Hole35Light
