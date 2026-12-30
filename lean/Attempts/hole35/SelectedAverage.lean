import Attempts.hole35.SelectedBridge

/-! C-R72 §5. Exact finite cylinder averages. Each term can have its
own bit count. No limit law or uniformity over the tested precision
is needed to obtain the average identity in BlockData. -/
namespace RelaxedCollatz.Hole35Light.ReverseWord.Selected
open Finset Filter
noncomputable section

private theorem split_sum (f : ℕ → ℝ) (m n : ℕ) :
    ∑ j ∈ range (m * n), f j =
      ∑ k ∈ range n, ∑ i ∈ range m, f (m * k + i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

private theorem cycle_sum (f : ℕ → ℝ) (m : ℕ)
    (hp : ∀ a b, a ≡ b [MOD m] → f a = f b) (a : ℕ) :
    ∑ j ∈ range m, f (a + j) = ∑ j ∈ range m, f j := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 := sum_range_succ (fun j => f (a + j)) m
    have h2 := sum_range_succ' (fun j => f (a + j)) m
    have he : f (a + m) = f (a + 0) := hp _ _ (by simp [Nat.ModEq])
    have hh : ∀ j, f (a.succ + j) = f (a + (j + 1)) := fun j => by congr 1; omega
    simp_rw [hh]
    linarith

private theorem classes (f : ℕ → ℝ) (q t a : ℕ)
    (hp : ∀ x y, x ≡ y [MOD 2 ^ q] → f x = f y) :
    (∑ k ∈ range (2 ^ q), ∑ i ∈ range (2 ^ t), f (a + (2 ^ t * k + i))) =
    2 ^ t * ∑ i ∈ range (2 ^ q), f i := by
  rw [← split_sum (fun x => f (a + x)), Nat.mul_comm, split_sum]
  simp_rw [← add_assoc, cycle_sum f _ hp]
  simp

theorem supported_average {w : Word} {f : ℕ → ℝ} {q t : ℕ}
    (hp : ∀ x y, x ≡ y [MOD 2 ^ q] → f x = f y)
    (hs : ∀ x, f x ≠ 0 → 2 ^ bits w ∣ 3 ^ w.length * x + num w)
    (ht : t ≤ bits w) (a : ℕ) :
    avg f q t a = if 2 ^ t ∣ 3 ^ w.length * a + num w
      then 2 ^ t * ((∑ i ∈ range (2 ^ q), f i) / 2 ^ q) else 0 := by
  have valid (x) (hx : f x ≠ 0) : 2 ^ t ∣ 3 ^ w.length * x + num w :=
    dvd_trans (pow_dvd_pow 2 ht) (hs x hx)
  have dv (k : ℕ) : 2 ^ t ∣ 3 ^ w.length * (2 ^ t * k) :=
    dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  unfold avg
  split_ifs with ha
  · have h (k : ℕ) : (∑ i ∈ range (2 ^ t), f (a + (2 ^ t * k + i))) =
        f (a + 2 ^ t * k) := by
      rw [sum_eq_single_of_mem 0 (mem_range.mpr (by positivity)), add_zero]
      intro i hi hne
      by_contra hne'
      have hx := valid _ hne'
      rw [← add_assoc, mul_add, mul_add, add_right_comm _ _ (num w), add_right_comm _ _ (num w)]
        at hx
      have hdiv := (Nat.dvd_add_iff_right (dvd_add ha (dv k))).mpr hx
      have hc : Nat.Coprime (2 ^ t) (3 ^ w.length) :=
        ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
      exact (mem_range.mp hi).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hne)
        (hc.dvd_of_dvd_mul_left hdiv))
    have hsum := classes f q t a hp
    simp_rw [h] at hsum
    rw [hsum, mul_div_assoc]
  · have hz (k : ℕ) : f (a + 2 ^ t * k) = 0 := by
      by_contra hne
      have hx := valid _ hne
      rw [mul_add, add_right_comm] at hx
      exact ha ((Nat.dvd_add_iff_left (dv k)).mpr hx)
    simp [hz]

/-- The three elementary properties required of each weighted prefix
density on the common finite grid. -/
structure PrefixDensity (Γ : ℕ → Finset Word) (d q : ℕ → ℕ) where
  f : ℕ → Word → ℕ → ℝ
  period : ∀ j, ∀ w ∈ Γ j, ∀ x y, x ≡ y [MOD 2 ^ q j] → f j w x = f j w y
  support : ∀ j, ∀ w ∈ Γ j, ∀ x, f j w x ≠ 0 → 2 ^ bits w ∣ 3 ^ w.length * x + num w
  mass : ∀ j, ∀ w ∈ Γ j,
    (∑ i ∈ range (2 ^ q j), f j w i) / 2 ^ q j = 1 / 3 ^ d j

variable {Γ : ℕ → Finset Word} {d q : ℕ → ℕ}

def PrefixDensity.g (F : PrefixDensity Γ d q) (j x : ℕ) : ℝ :=
  ∑ w ∈ Γ j, F.f j w x

theorem PrefixDensity.average (F : PrefixDensity Γ d q)
    (j t a : ℕ) (h : ∀ w ∈ Γ j, t ≤ bits w) :
    avg (F.g j) (q j) t a = 2 ^ t * law Γ d j t a := by
  unfold avg PrefixDensity.g
  rw [sum_comm, Finset.sum_div]
  have hh (w : Word) (hw : w ∈ Γ j) :
      (∑ k ∈ range (2 ^ q j), F.f j w (a + 2 ^ t * k)) / 2 ^ q j =
      if 2 ^ t ∣ 3 ^ w.length * a + num w then 2 ^ t * (1 / 3 ^ d j : ℝ) else 0 := by
    rw [← F.mass j w hw]
    exact supported_average (F.period j w hw) (F.support j w hw) (h w hw) a
  rw [sum_congr rfl hh, ← sum_filter, sum_const, nsmul_eq_mul]
  unfold law hits
  ring

def PrefixDensity.toBlockData (F : PrefixDensity Γ d q) {p K : ℝ} {B C : ℕ}
    (hp : 0 < p) (hK : 0 ≤ K)
    (len : ∀ j, ∀ v ∈ Γ j, v.length = d j)
    (cut : ∀ N : ℕ, 0 < N → ∀ᶠ j in atTop, ∀ v ∈ Γ j, CutBounds B C N v)
    (mass : ∀ᶠ j in atTop, p ≤ law Γ d j 0 0)
    (step : ∀ᶠ j in atTop, ∀ z, BlockStep K B F.g j z) : BlockData where
  Γ := Γ
  d := d
  q := q
  g := F.g
  p := p
  K := K
  B := B
  C := C
  hp := hp
  hK := hK
  len := len
  cut := cut
  period := fun j a b hab => sum_congr rfl fun w hw => F.period j w hw a b hab
  mass := mass
  average := by
    intro t a
    filter_upwards [cut (t + 1) (by omega)] with j hj
    exact F.average j t a (fun w hw => le_trans (Nat.le_succ t) (hj w hw).1)
  step := step

#print axioms supported_average
#print axioms PrefixDensity.toBlockData

private theorem affine_sum (w : Word) (q : ℕ) (h : ℕ → ℝ) :
    (∑ i ∈ range (2 ^ q), h ((3 ^ w.length * i + num w) % 2 ^ q)) =
      ∑ z ∈ range (2 ^ q), h z := by
  let f := fun i => (3 ^ w.length * i + num w) % 2 ^ q
  let R := range (2 ^ q)
  have hi : Set.InjOn f ↑R := by
    intro i hi j hj h
    have hc : Nat.Coprime (2 ^ q) (3 ^ w.length) :=
      ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
    have hh : 3 ^ w.length * i + num w ≡ 3 ^ w.length * j + num w [MOD 2 ^ q] := h
    exact (Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) hh)).eq_of_lt_of_lt
        (mem_range.mp hi) (mem_range.mp hj)
  have he : R.image f = R := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x, _, rfl⟩ := mem_image.mp hz
      exact mem_range.mpr (Nat.mod_lt _ (by positivity))
    · exact (card_image_of_injOn hi).ge
  calc
    _ = ∑ z ∈ R.image f, h z := (sum_image hi).symm
    _ = _ := by rw [he]

def grid (d s : ℕ) (h : ℕ → ℝ) (z : ℕ) : ℝ :=
  if 2 ^ s ∣ z then slope d s * h (z / 2 ^ s) else 0

theorem grid_mass {s q : ℕ} (d : ℕ) (h : ℕ → ℝ) (hs : s ≤ q)
    (hh : ∑ z ∈ range (2 ^ (q - s)), h z = 2 ^ (q - s)) :
    (∑ z ∈ range (2 ^ q), grid d s h z) / 2 ^ q = 1 / 3 ^ d := by
  have hrow (k : ℕ) : ∑ i ∈ range (2 ^ s), grid d s h (2 ^ s * k + i) =
      slope d s * h k := by
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (by positivity)), add_zero]
    · rw [grid, ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by positivity)]
    intro i hi hne
    rw [grid, ite_eq_right]
    intro hdiv
    exact (mem_range.mp hi).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hne)
      ((Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr hdiv))
  have eq : 2 ^ q = 2 ^ s * 2 ^ (q - s) := by rw [← pow_add, Nat.add_sub_of_le hs]
  rw [eq, split_sum]
  simp_rw [hrow]
  rw [← Finset.mul_sum, hh, slope]
  have hpow : (2 : ℝ) ^ q = 2 ^ s * 2 ^ (q - s) := by exact_mod_cast eq
  rw [hpow]
  field_simp

/-- Build all weighted prefix densities from arbitrary normalized tail
tables, allowed to depend on both the cut and the prefix. -/
def fromTables (h : ℕ → Word → ℕ → ℝ)
    (cost : ∀ j, ∀ w ∈ Γ j, bits w ≤ q j)
    (norm : ∀ j, ∀ w ∈ Γ j, ∑ z ∈ range (2 ^ (q j - bits w)), h j w z =
      (2 : ℝ) ^ (q j - bits w)) : PrefixDensity Γ d q where
  f := fun j w x => grid (d j) (bits w) (h j w) ((3 ^ w.length * x + num w) % 2 ^ q j)
  period := by
    intro j w _ x y hxy
    exact congrArg _ ((hxy.mul_left (3 ^ w.length)).add_right (num w) :
      (3 ^ w.length * x + num w) % 2 ^ q j = (3 ^ w.length * y + num w) % 2 ^ q j)
  support := by
    intro j w hw x hne
    by_contra hdiv
    apply hne
    exact ite_eq_right (mt (Nat.dvd_mod_iff (pow_dvd_pow 2 (cost j w hw))).mp hdiv)
  mass := by
    intro j w hw
    rw [affine_sum]
    exact grid_mass _ _ (cost j w hw) (norm j w hw)

#print axioms fromTables

/-- Full finite reduction. The open estimates concern the retained cuts
and the signed increment at a single block. Constants B and C control
the real offset and stopping depth. -/
theorem wordBound_of_tables (h : ℕ → Word → ℕ → ℝ)
    (cost : ∀ j, ∀ w ∈ Γ j, bits w ≤ q j)
    (norm : ∀ j, ∀ w ∈ Γ j, ∑ z ∈ range (2 ^ (q j - bits w)), h j w z =
      (2 : ℝ) ^ (q j - bits w))
    {p K : ℝ} {B C : ℕ} (hp : 0 < p) (hK : 0 ≤ K)
    (len : ∀ j, ∀ v ∈ Γ j, v.length = d j)
    (cut : ∀ N : ℕ, 0 < N → ∀ᶠ j in atTop, ∀ v ∈ Γ j, CutBounds B C N v)
    (mass : ∀ᶠ j in atTop, p ≤ law Γ d j 0 0)
    (step : ∀ᶠ j in atTop, ∀ z, BlockStep K B (fromTables (d := d) h cost norm).g j z) :
    WordBound :=
  wordBound ((fromTables h cost norm).toBlockData hp hK len cut mass step)

#print axioms wordBound_of_tables

/-- A single normalized density at precision b can serve as the tail
table for every word, even with different bit counts. -/
theorem table_lift {b n : ℕ} (h : ℕ → ℝ) (hb : b ≤ n)
    (hp : ∀ x y, x ≡ y [MOD 2 ^ b] → h x = h y)
    (hn : ∑ i ∈ range (2 ^ b), h i = 2 ^ b) :
    ∑ i ∈ range (2 ^ n), h i = 2 ^ n := by
  have eq : 2 ^ n = 2 ^ b * 2 ^ (n - b) := by rw [← pow_add, Nat.add_sub_of_le hb]
  rw [eq, split_sum]
  simp_rw [cycle_sum h _ hp, hn]
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← pow_add, Nat.sub_add_cancel hb]

/-- A bound on the final offset controls every shorter prefix. -/
theorem prefix_bound {B : ℕ} (u w : Word)
    (h : num (u ++ w) ≤ 3 ^ (u ++ w).length * B) :
    num w ≤ 3 ^ w.length * B := by
  rw [num_append, List.length_append, pow_add, mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans h)
    (by positivity : 0 < 3 ^ u.length)

/-- Uniform upper bounds on prefix length in terms of the preceding
cost suffice for the first-crossing condition. -/
theorem cut_of_growth {B C N : ℕ} {v : Word} (hb : N ≤ bits v)
    (h : num v ≤ 3 ^ v.length * B)
    (hL : ∀ u w : Word, v = u ++ w → w.length + 1 ≤ C * (bits w + 1)) :
    CutBounds B C N v := by
  refine ⟨hb, ?_⟩
  intro u i w he hlt _
  have hl := hL (u ++ [i]) w (by simp [he])
  rw [he] at h
  exact ⟨hl.trans (Nat.mul_le_mul_left _ hlt), prefix_bound _ _ h⟩

#print axioms table_lift
#print axioms cut_of_growth
end
end RelaxedCollatz.Hole35Light.ReverseWord.Selected
