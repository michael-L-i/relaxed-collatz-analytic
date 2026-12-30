import Mathlib.Tactic.Ring

/-!
# Track `hole35`, scoped attack (rounds 1–3, ledger A528–A530): Mersenne normal form, light-import file

STANDALONE: imports only `Mathlib.Tactic.Ring` (about 1.4 GiB RSS) because the full `import Mathlib` chain of the
library exceeds the 2 GiB research memory limit.  `cOf` is restated here with the same definition as
`RelaxedCollatz.cOf` (`ClosedForm.lean`); linking the two is a one-line `rfl`-style lemma once a full build is possible.

* `two_Bq`      : `2·B_n + 1 = 3^n` for `B_0 = 0, B_(n+1) = 3 B_n + 1`.
* `cOf_eq`      : N1, the Mersenne normal form: `Σ 3^i 2^(l_i) = Σ 3^i (2^(l_i) − 1) + B_n`.
* `mOf_append`, `cOf_append` : head/tail splitting.
* `mOf_pad`     : a zero exponent adds nothing (level independence of the stable set).
* `head_tail`   : `Z = 2 c_v + 3^v Z_tail` in additive form: `2 q + 3^v = 2 c_v + 3^v (2 q_tail) + 1`.
* `mOf_mod_three` : a Mersenne sum is never `≡ 2 (mod 3)` (the trivial holes).
-/

namespace RelaxedCollatz.Hole35Light

/-- Staircase sum, same definition as `RelaxedCollatz.cOf`. -/
def cOf : List Nat → Nat
  | [] => 0
  | h :: t => 3 * cOf t + 2 ^ h

/-- Mersenne-digit sum `Σ 3^i (2^(l_i) − 1)`. -/
def mOf : List Nat → Nat
  | [] => 0
  | h :: t => 3 * mOf t + (2 ^ h - 1)

/-- `B_n = (3^n − 1)/2`, defined by recursion. -/
def Bq : Nat → Nat
  | 0 => 0
  | n + 1 => 3 * Bq n + 1

theorem two_Bq (n : Nat) : 2 * Bq n + 1 = 3 ^ n := by
  induction n with
  | zero => simp [Bq]
  | succ n ih => simp only [Bq, Nat.pow_succ]; omega

/-- **N1 (Mersenne normal form).** -/
theorem cOf_eq (l : List Nat) : cOf l = mOf l + Bq l.length := by
  induction l with
  | nil => simp [cOf, mOf, Bq]
  | cons h t ih =>
    have h1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    simp only [cOf, mOf, Bq, List.length_cons, ih]
    omega

theorem cOf_append (l m : List Nat) : cOf (l ++ m) = cOf l + 3 ^ l.length * cOf m := by
  induction l with
  | nil => simp [cOf]
  | cons h t ih => simp only [List.cons_append, cOf, ih, List.length_cons, Nat.pow_succ]; ring

theorem mOf_append (l m : List Nat) : mOf (l ++ m) = mOf l + 3 ^ l.length * mOf m := by
  induction l with
  | nil => simp [mOf]
  | cons h t ih => simp only [List.cons_append, mOf, ih, List.length_cons, Nat.pow_succ]; ring

/-- A zero exponent adds nothing: the stable set does not depend on the level. -/
theorem mOf_pad (l : List Nat) : mOf (l ++ [0]) = mOf l := by
  rw [mOf_append]; simp [mOf]

/-- **Head/tail identity** (`Z = 2 c_v + 3^v Z_tail` with `Z = 2q − 1`), in additive form. -/
theorem head_tail (l m : List Nat) :
    2 * mOf (l ++ m) + 3 ^ l.length = 2 * cOf l + 3 ^ l.length * (2 * mOf m) + 1 := by
  rw [mOf_append, cOf_eq]
  have h := two_Bq l.length
  have e : 3 ^ l.length * (2 * mOf m) = 2 * (3 ^ l.length * mOf m) := by ring
  rw [e]; omega

theorem two_pow_mod_three (h : Nat) : 2 ^ h % 3 = 1 ∨ 2 ^ h % 3 = 2 := by
  induction h with
  | zero => simp
  | succ h ih => rw [Nat.pow_succ]; omega

/-- **Trivial holes.** A Mersenne-digit sum is never `≡ 2 (mod 3)`. -/
theorem mOf_mod_three (l : List Nat) : mOf l % 3 ≠ 2 := by
  cases l with
  | nil => simp [mOf]
  | cons h t =>
    have h1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    have h2 := two_pow_mod_three h
    simp only [mOf]; omega

#print axioms cOf_eq
#print axioms head_tail
#print axioms mOf_pad
#print axioms mOf_mod_three

theorem cOf_map_add (k : Nat) (l : List Nat) : cOf (l.map (· + k)) = 2 ^ k * cOf l := by
  induction l with
  | nil => simp [cOf]
  | cons h t ih => simp only [List.map_cons, cOf, ih, Nat.pow_add]; ring

/-- `q ∈ A_c`: a non-increasing Mersenne-digit representation with all exponents `≤ c`. -/
def InA (c q : Nat) : Prop := ∃ l : List Nat, l.Pairwise (· ≥ ·) ∧ (∀ h ∈ l, h ≤ c) ∧ mOf l = q

/-- A capped head: a staircase of length `v` with all exponents in `[ℓ, c]` and sum `C`. -/
def HeadF (v ℓ c C : Nat) : Prop :=
  ∃ l : List Nat, l.length = v ∧ l.Pairwise (· ≥ ·) ∧ (∀ h ∈ l, ℓ ≤ h ∧ h ≤ c) ∧ cOf l = C

/-- **Glue lemma** (the `⇐` half of the shell / capped criterion, A532 and A537): a head with exponents in
`[ℓ, c]` and sum `C`, and a tail in `A_ℓ` with value `t`, give `q ∈ A_c` with `q + B_v = C + 3^v t`. -/
theorem glue {v ℓ c C t q : Nat} (hle : ℓ ≤ c) (hh : HeadF v ℓ c C) (ht : InA ℓ t)
    (hq : q + Bq v = C + 3 ^ v * t) : InA c q := by
  obtain ⟨l, hlen, hlp, hlb, hlc⟩ := hh
  obtain ⟨m, hmp, hmb, hmt⟩ := ht
  refine ⟨l ++ m, ?_, ?_, ?_⟩
  · rw [List.pairwise_append]
    exact ⟨hlp, hmp, fun a ha b hb => Nat.le_trans (hmb b hb) (hlb a ha).1⟩
  · intro h hmem
    rcases List.mem_append.mp hmem with h1 | h1
    · exact (hlb h h1).2
    · exact Nat.le_trans (hmb h h1) hle
  · have e1 : mOf (l ++ m) + Bq v = C + 3 ^ v * t := by
      rw [mOf_append, hlen, hmt, ← hlc, cOf_eq, hlen]; ring
    omega

/-- **Descent form** (A533): if `2^(c−ℓ)·2^ℓ`-type head exists, i.e. a head of `2^c` with exponents `≥ ℓ`, and `r ∈ A_ℓ`,
then `2^c − B_v + 3^v r ∈ A_c`.  Contrapositive: a hole `q = 2^c − B_v + 3^v r` forces `r ∉ A_ℓ`. -/
theorem descent {v ℓ c r q : Nat} (hle : ℓ ≤ c) (hh : HeadF v ℓ c (2 ^ c)) (hq : q + Bq v = 2 ^ c + 3 ^ v * r)
    (hr : InA ℓ r) : InA c q := glue hle hh hr hq

#print axioms glue
#print axioms descent

/-! ## Round 21 (A548): the reach identity as a bound — no negative shadow

Paper statement (A530, "Shadow lemma"): if a staircase `c = Σ_{i<v} 3^i 2^(l_i)` with all exponents `≤ H` satisfies
`c ≡ 2^H (mod 3^v)`, then `c ≤ 2^H` (the integer `ν = (2^H − c)/3^v` is `≥ 0`: negative integers never reach 1).
Proved here directly by induction on the staircase, with the invariant generalised to `2^H · m`, `m ≥ 1`. -/

theorem mod3_cancel (a b : Nat) (ha : a % 3 = 1 ∨ a % 3 = 2) (h : (a * b) % 3 = 0) : b % 3 = 0 := by
  rw [Nat.mul_mod] at h
  have hb : b % 3 < 3 := Nat.mod_lt _ (by decide)
  rcases ha with ha | ha <;> rw [ha] at h <;> omega

/-- **No negative shadow.** A non-increasing staircase with exponents `≤ H` is never `2^H·m + 3^v·μ` with `m, μ ≥ 1`. -/
theorem no_neg_shadow : ∀ (l : List Nat), l.Pairwise (· ≥ ·) → ∀ (H m μ : Nat), (∀ x ∈ l, x ≤ H) → 1 ≤ m → 1 ≤ μ →
    cOf l ≠ 2 ^ H * m + 3 ^ l.length * μ := by
  intro l
  induction l with
  | nil =>
    intro _ H m μ _ hm hμ h
    simp only [cOf, List.length_nil, Nat.pow_zero, Nat.one_mul] at h
    omega
  | cons h t ih =>
    intro hp H m μ hb hm hμ heq
    have hh : h ≤ H := hb h (by simp)
    have ht : t.Pairwise (· ≥ ·) := hp.of_cons
    have hbt : ∀ x ∈ t, x ≤ h := fun x hx => List.rel_of_pairwise_cons hp hx
    simp only [cOf, List.length_cons] at heq
    have hpow : 2 ^ H = 2 ^ h * 2 ^ (H - h) := by
      rw [← Nat.pow_add]; congr 1; omega
    have e0 : 2 ^ H * m = 2 ^ h * (2 ^ (H - h) * m) := by rw [hpow]; ring
    have hK : 1 ≤ 2 ^ (H - h) * m := Nat.mul_pos Nat.one_le_two_pow hm
    have e3 : 3 ^ (t.length + 1) * μ = 3 * (3 ^ t.length * μ) := by rw [Nat.pow_succ]; ring
    rw [e0, e3] at heq
    generalize 2 ^ (H - h) * m = K at heq hK
    rcases Nat.lt_or_ge K 2 with hlt | hge
    · -- K = 1: cOf t = 3^n μ, impossible
      have hK1 : K = 1 := by omega
      subst hK1
      have e4 : cOf t = 3 ^ t.length * μ := by
        have : 2 ^ h * 1 = 2 ^ h := Nat.mul_one _
        rw [this] at heq; omega
      cases t with
      | nil =>
        simp only [cOf, List.length_nil, Nat.pow_zero, Nat.one_mul] at e4
        omega
      | cons h' t' =>
        simp only [cOf, List.length_cons] at e4
        have e5 : 3 ^ (t'.length + 1) * μ = 3 * (3 ^ t'.length * μ) := by rw [Nat.pow_succ]; ring
        rw [e5] at e4
        have := two_pow_mod_three h'
        omega
    · -- K ≥ 2: K − 1 = 3 m' and the tail satisfies the same equation with H := h
      have hmul : (2 ^ h * (K - 1)) % 3 = 0 := by
        have e6 : 2 ^ h * K = 2 ^ h * (K - 1) + 2 ^ h := by
          have : K = (K - 1) + 1 := by omega
          calc 2 ^ h * K = 2 ^ h * ((K - 1) + 1) := by rw [← this]
            _ = 2 ^ h * (K - 1) + 2 ^ h := by ring
        rw [e6] at heq; omega
      have hdiv : (K - 1) % 3 = 0 := mod3_cancel _ _ (two_pow_mod_three h) hmul
      have hm' : K = 3 * ((K - 1) / 3) + 1 := by omega
      have hm1 : 1 ≤ (K - 1) / 3 := by omega
      have e7 : 2 ^ h * K = 3 * (2 ^ h * ((K - 1) / 3)) + 2 ^ h := by
        calc 2 ^ h * K = 2 ^ h * (3 * ((K - 1) / 3) + 1) := by rw [← hm']
          _ = 3 * (2 ^ h * ((K - 1) / 3)) + 2 ^ h := by ring
      rw [e7] at heq
      have e8 : cOf t = 2 ^ h * ((K - 1) / 3) + 3 ^ t.length * μ := by omega
      exact ih ht h ((K - 1) / 3) μ hbt hm1 hμ e8

/-- **Shadow bound.** A staircase of length `v` with exponents `≤ H` that is `≡ 2^H (mod 3^v)` is `≤ 2^H`. -/
theorem shadow_le (l : List Nat) (hp : l.Pairwise (· ≥ ·)) (H : Nat) (hb : ∀ x ∈ l, x ≤ H)
    (hmod : cOf l % 3 ^ l.length = 2 ^ H % 3 ^ l.length) : cOf l ≤ 2 ^ H := by
  rcases Nat.lt_or_ge (2 ^ H) (cOf l) with h | h
  · exfalso
    have h0 : (cOf l - 2 ^ H) % 3 ^ l.length = 0 := Nat.sub_mod_eq_zero_of_mod_eq hmod
    have h1 := Nat.div_add_mod (cOf l - 2 ^ H) (3 ^ l.length)
    rw [h0, Nat.add_zero] at h1
    have hμ : 1 ≤ (cOf l - 2 ^ H) / 3 ^ l.length := by
      rcases Nat.eq_zero_or_pos ((cOf l - 2 ^ H) / 3 ^ l.length) with hz | hz
      · rw [hz, Nat.mul_zero] at h1; omega
      · exact hz
    have e : cOf l = 2 ^ H * 1 + 3 ^ l.length * ((cOf l - 2 ^ H) / 3 ^ l.length) := by
      rw [h1, Nat.mul_one]; omega
    exact no_neg_shadow l hp H 1 _ hb (Nat.le_refl 1) hμ e
  · exact h

#print axioms no_neg_shadow
#print axioms shadow_le

/-! ## Round 22 (A549): the Centre Lemma

Paper (A530): if `3^v ∣ Z − 2^(L+1)` and `3^v > 2^L` then `q` is a hole.  List form proved here: with `2^H + 2 ≤ 3^v`
there is NO non-increasing Mersenne representation `w` (exponents `≤ H`, at least `v` digits) of a number `q` with
`q + B_v = 2^H + 3^v · r`, `r ≥ 1`.  (For `r = 0` the number `2^H − B_v` can be a member: that is the edge cell.) -/

theorem cOf_ge_two (l : List Nat) (h : ∀ x ∈ l, 1 ≤ x) : 2 * Bq l.length ≤ cOf l := by
  induction l with
  | nil => simp [cOf, Bq]
  | cons a t ih =>
    have ha : 1 ≤ a := h a (by simp)
    have h2 : 2 ≤ 2 ^ a := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) ha
      simpa using this
    have iht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [cOf, Bq, List.length_cons]
    omega

theorem mOf_pos_exists (m : List Nat) (h : 1 ≤ mOf m) : ∃ x ∈ m, 1 ≤ x := by
  induction m with
  | nil => simp [mOf] at h
  | cons a t ih =>
    by_cases ha : 1 ≤ a
    · exact ⟨a, by simp, ha⟩
    · have ha0 : a = 0 := by omega
      subst ha0
      simp only [mOf, Nat.pow_zero, Nat.sub_self, Nat.add_zero] at h
      obtain ⟨x, hx, hx1⟩ := ih (by omega)
      exact ⟨x, List.mem_cons_of_mem _ hx, hx1⟩

/-- **Centre Lemma.** -/
theorem centre_lemma (w : List Nat) (hw : w.Pairwise (· ≥ ·)) (H v r : Nat) (hb : ∀ x ∈ w, x ≤ H)
    (hlen : v ≤ w.length) (hv : 2 ^ H + 2 ≤ 3 ^ v) (hr : 1 ≤ r)
    (hq : mOf w + Bq v = 2 ^ H + 3 ^ v * r) : False := by
  obtain ⟨l, m, rfl, hl⟩ : ∃ l m, w = l ++ m ∧ l.length = v :=
    ⟨w.take v, w.drop v, (List.take_append_drop v w).symm, by rw [List.length_take]; exact Nat.min_eq_left hlen⟩
  have hpw := List.pairwise_append.mp hw
  rw [mOf_append, hl] at hq
  have hc := cOf_eq l
  rw [hl] at hc
  have key : cOf l + 3 ^ v * mOf m = 2 ^ H + 3 ^ v * r := by omega
  have hmod : cOf l % 3 ^ l.length = 2 ^ H % 3 ^ l.length := by
    rw [hl]
    have h1 : (cOf l + 3 ^ v * mOf m) % 3 ^ v = cOf l % 3 ^ v := Nat.add_mul_mod_self_left _ _ _
    have h2 : (2 ^ H + 3 ^ v * r) % 3 ^ v = 2 ^ H % 3 ^ v := Nat.add_mul_mod_self_left _ _ _
    rw [← h1, ← h2, key]
  have hle := shadow_le l hpw.1 H (fun x hx => hb x (List.mem_append_left m hx)) hmod
  have hmr : mOf m = r := by
    rcases Nat.lt_trichotomy (mOf m) r with h | h | h
    · have h3 := Nat.mul_le_mul_left (3 ^ v) (show mOf m + 1 ≤ r from h)
      have e : 3 ^ v * (mOf m + 1) = 3 ^ v * mOf m + 3 ^ v := by ring
      rw [e] at h3; omega
    · exact h
    · have h3 := Nat.mul_le_mul_left (3 ^ v) (show r + 1 ≤ mOf m from h)
      have e : 3 ^ v * (r + 1) = 3 ^ v * r + 3 ^ v := by ring
      rw [e] at h3; omega
  have hc2 : cOf l = 2 ^ H := by rw [hmr] at key; omega
  obtain ⟨x, hx, hx1⟩ := mOf_pos_exists m (by omega)
  have hall : ∀ y ∈ l, 1 ≤ y := fun y hy => Nat.le_trans hx1 (hpw.2.2 y hy x hx)
  have hge := cOf_ge_two l hall
  rw [hl] at hge
  have h4 := two_Bq v
  omega

#print axioms centre_lemma

theorem mOf_replicate_zero (k : Nat) : mOf (List.replicate k 0) = 0 := by
  induction k with
  | zero => simp [mOf]
  | succ k ih => simp [List.replicate_succ, mOf, ih]

/-- **Centre Lemma, membership form**: if `2^H + 2 ≤ 3^v` and `r ≥ 1`, the number `q = 2^H − B_v + 3^v r` is not in `A_H`
(no padding hypothesis: a representation is padded with zero exponents). -/
theorem centre_hole {H v r q : Nat} (hv : 2 ^ H + 2 ≤ 3 ^ v) (hr : 1 ≤ r) (hq : q + Bq v = 2 ^ H + 3 ^ v * r) :
    ¬ InA H q := by
  rintro ⟨w, hw, hb, rfl⟩
  refine centre_lemma (w ++ List.replicate v 0) ?_ H v r ?_ ?_ hv hr ?_
  · rw [List.pairwise_append]
    refine ⟨hw, by simp [List.pairwise_replicate], fun a _ b hb' => ?_⟩
    have := List.eq_of_mem_replicate hb'
    omega
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact hb x h
    · have := List.eq_of_mem_replicate h
      omega
  · simp
  · rw [mOf_append, mOf_replicate_zero]; simpa using hq

#print axioms centre_hole

/-! ## Round 23 (A550): the capped criterion, both directions

`q ∈ A_c` and `q + B_v + 3^v s = 2^c + 3^v r` (i.e. `2q − 1 ≡ 2^(c+1) (mod 3^v)`, with `r − s` the signed parameter)
hold iff there are `ν`, `ℓ ≤ c`, a head of length `v` with exponents in `[ℓ, c]` and sum `2^c − 3^v ν`, and a tail
`t ∈ A_ℓ` with `t + s = ν + r`. -/

theorem three_pow_pos (v : Nat) : 0 < 3 ^ v := by
  induction v with
  | zero => simp
  | succ v ih => rw [Nat.pow_succ]; omega

theorem InA.pad {c q : Nat} (h : InA c q) (v : Nat) :
    ∃ w : List Nat, w.Pairwise (· ≥ ·) ∧ (∀ x ∈ w, x ≤ c) ∧ mOf w = q ∧ v ≤ w.length := by
  obtain ⟨w, hw, hb, rfl⟩ := h
  refine ⟨w ++ List.replicate v 0, ?_, ?_, ?_, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨hw, by simp [List.pairwise_replicate], fun a _ b hb' => ?_⟩
    have := List.eq_of_mem_replicate hb'
    omega
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact hb x h
    · have := List.eq_of_mem_replicate h
      omega
  · rw [mOf_append, mOf_replicate_zero]; simp
  · simp

theorem exists_sep (c : Nat) : ∀ (l m : List Nat), (∀ a ∈ l, ∀ b ∈ m, b ≤ a) → (∀ b ∈ m, b ≤ c) →
    ∃ ℓ, ℓ ≤ c ∧ (∀ a ∈ l, ℓ ≤ a) ∧ (∀ b ∈ m, b ≤ ℓ) := by
  intro l
  induction l with
  | nil =>
    intro m _ hm
    exact ⟨c, Nat.le_refl c, (by intro a ha; cases ha), hm⟩
  | cons a t ih =>
    intro m hx hm
    obtain ⟨ℓ0, h0, h1, h2⟩ := ih m (fun a' ha' b hb => hx a' (List.mem_cons_of_mem _ ha') b hb) hm
    refine ⟨min a ℓ0, Nat.le_trans (Nat.min_le_right _ _) h0, ?_, ?_⟩
    · intro a' ha'
      rcases List.mem_cons.mp ha' with h | h
      · rw [h]; exact Nat.min_le_left _ _
      · exact Nat.le_trans (Nat.min_le_right _ _) (h1 a' h)
    · intro b hb
      exact Nat.le_min.mpr ⟨hx a (by simp) b hb, h2 b hb⟩

/-- **Capped criterion, `⇒` half.** -/
theorem criterion_mp {c q v s r : Nat} (hA : InA c q) (hq : q + Bq v + 3 ^ v * s = 2 ^ c + 3 ^ v * r) :
    ∃ ν ℓ C t, ℓ ≤ c ∧ HeadF v ℓ c C ∧ C + 3 ^ v * ν = 2 ^ c ∧ InA ℓ t ∧ t + s = ν + r := by
  obtain ⟨w, hw, hb, rfl, hlen⟩ := hA.pad v
  obtain ⟨l, m, rfl, hl⟩ : ∃ l m, w = l ++ m ∧ l.length = v :=
    ⟨w.take v, w.drop v, (List.take_append_drop v w).symm, by rw [List.length_take]; exact Nat.min_eq_left hlen⟩
  have hpw := List.pairwise_append.mp hw
  rw [mOf_append, hl] at hq
  have hc := cOf_eq l
  rw [hl] at hc
  have key : cOf l + 3 ^ v * (mOf m + s) = 2 ^ c + 3 ^ v * r := by rw [Nat.mul_add]; omega
  have hmod : cOf l % 3 ^ l.length = 2 ^ c % 3 ^ l.length := by
    rw [hl]
    have h1 : (cOf l + 3 ^ v * (mOf m + s)) % 3 ^ v = cOf l % 3 ^ v := Nat.add_mul_mod_self_left _ _ _
    have h2 : (2 ^ c + 3 ^ v * r) % 3 ^ v = 2 ^ c % 3 ^ v := Nat.add_mul_mod_self_left _ _ _
    rw [← h1, ← h2, key]
  have hbl : ∀ x ∈ l, x ≤ c := fun x hx => hb x (List.mem_append_left m hx)
  have hbm : ∀ x ∈ m, x ≤ c := fun x hx => hb x (List.mem_append_right l hx)
  have hle := shadow_le l hpw.1 c hbl hmod
  have h0 : (2 ^ c - cOf l) % 3 ^ v = 0 := by
    rw [hl] at hmod; exact Nat.sub_mod_eq_zero_of_mod_eq hmod.symm
  have h1 := Nat.div_add_mod (2 ^ c - cOf l) (3 ^ v)
  rw [h0, Nat.add_zero] at h1
  have hν : cOf l + 3 ^ v * ((2 ^ c - cOf l) / 3 ^ v) = 2 ^ c := by omega
  have htail : mOf m + s = (2 ^ c - cOf l) / 3 ^ v + r := by
    apply Nat.eq_of_mul_eq_mul_left (three_pow_pos v)
    rw [Nat.mul_add (3 ^ v) ((2 ^ c - cOf l) / 3 ^ v) r]; omega
  obtain ⟨ℓ, hℓc, hℓl, hℓm⟩ := exists_sep c l m (fun a ha b hb' => hpw.2.2 a ha b hb') hbm
  exact ⟨(2 ^ c - cOf l) / 3 ^ v, ℓ, cOf l, mOf m, hℓc,
    ⟨l, hl, hpw.1, fun h hh => ⟨hℓl h hh, hbl h hh⟩, rfl⟩, hν, ⟨m, hpw.2.1, hℓm, rfl⟩, htail⟩

/-- **Capped criterion** (A532, A537): membership in `A_c` of a number with `2q − 1 ≡ 2^(c+1) (mod 3^v)`. -/
theorem criterion {c q v s r : Nat} (hq : q + Bq v + 3 ^ v * s = 2 ^ c + 3 ^ v * r) :
    InA c q ↔ ∃ ν ℓ C t, ℓ ≤ c ∧ HeadF v ℓ c C ∧ C + 3 ^ v * ν = 2 ^ c ∧ InA ℓ t ∧ t + s = ν + r := by
  constructor
  · intro hA; exact criterion_mp hA hq
  · rintro ⟨ν, ℓ, C, t, hℓ, hh, hC, ht, hts⟩
    refine glue hℓ hh ht ?_
    have e1 : 3 ^ v * (t + s) = 3 ^ v * (ν + r) := by rw [hts]
    rw [Nat.mul_add, Nat.mul_add] at e1
    omega

#print axioms criterion_mp
#print axioms criterion

/-! ## Round 24 (A551): the block bound and the Centre Lemma in its paper form

Block `L`: `2^L − 1 ≤ q < 2^(L+2) − 1` and `q ≡ 2^L − 1 (mod 3)`.  Only the upper bound `q + 1 < 2^(L+2)` and the class
`(q + 1) % 3 = 2^L % 3` are used as hypotheses (the lower bound is not needed, so the statements are slightly stronger).
Every non-increasing Mersenne representation of such `q` has all exponents `≤ L`. -/

theorem top_le (w : List Nat) (hw : w.Pairwise (· ≥ ·)) : ∀ x ∈ w, 2 ^ x ≤ mOf w + 1 := by
  cases w with
  | nil => intro x hx; cases hx
  | cons h t =>
    intro x hx
    have h1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    have hh : 2 ^ h ≤ mOf (h :: t) + 1 := by simp only [mOf]; omega
    rcases List.mem_cons.mp hx with e | e
    · rw [e]; exact hh
    · exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (List.rel_of_pairwise_cons hw e)) hh

/-- **Block bound.** -/
theorem block_bound (w : List Nat) (hw : w.Pairwise (· ≥ ·)) (L : Nat) (hlt : mOf w + 1 < 2 ^ (L + 2))
    (hcls : (mOf w + 1) % 3 = 2 ^ L % 3) : ∀ x ∈ w, x ≤ L := by
  cases w with
  | nil => intro x hx; cases hx
  | cons h t =>
    have h1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    have hsize : 2 ^ h ≤ mOf (h :: t) + 1 := top_le _ hw h (by simp)
    have hh1 : h ≤ L + 1 := by
      rcases Nat.lt_or_ge h (L + 2) with hlt' | hge
      · omega
      · have := Nat.pow_le_pow_right (by decide : 0 < 2) hge
        omega
    have hmod : 2 ^ h % 3 = 2 ^ L % 3 := by
      simp only [mOf] at hcls; omega
    have hhL : h ≤ L := by
      rcases Nat.lt_or_ge h (L + 1) with hlt' | hge
      · omega
      · have e : h = L + 1 := by omega
        rw [e, Nat.pow_succ] at hmod
        have := two_pow_mod_three L
        omega
    intro x hx
    rcases List.mem_cons.mp hx with e | e
    · rw [e]; exact hhL
    · exact Nat.le_trans (List.rel_of_pairwise_cons hw e) hhL

/-- **Centre Lemma, paper form** (A530): `q` in block `L`, `q = 2^L − B_v + 3^v r` with `r ≥ 1` and `2^L + 2 ≤ 3^v`
is a hole: it is in no `A_c`.  (Paper: `3^v ∣ Z − 2^(L+1)`, `Z = 2q − 1`, `t = 2r − 1 ≥ 1`, `3^v > 2^L`, `L ≥ 4`.  The
hypothesis `2^L + 2 ≤ 3^v` replaces "`3^v > 2^L` and `L ≥ 4`": without it the statement is false exactly when
`2^L + 1 = 3^v`, i.e. `(L, v) = (1, 1)`, `(3, 2)`, where `4 = mOf [1, 1]` and `13 = mOf [1, 1, 1]` are members.) -/
theorem centre_block {L v r q : Nat} (hlt : q + 1 < 2 ^ (L + 2)) (hcls : (q + 1) % 3 = 2 ^ L % 3)
    (hv : 2 ^ L + 2 ≤ 3 ^ v) (hr : 1 ≤ r) (hq : q + Bq v = 2 ^ L + 3 ^ v * r) : ∀ c, ¬ InA c q := by
  rintro c ⟨w, hw, _, rfl⟩
  exact centre_hole hv hr hq ⟨w, hw, block_bound w hw L hlt hcls, rfl⟩

#print axioms block_bound
#print axioms centre_block

/-- Control instances: `30 = 2^4 − B_3 + 3^3` (block 4, `v = 3`, `r = 1`) is a hole; `12 = mOf [2, 2]` is a member
(a positive control of `InA` only; it is `2^4 − B_2`, and `v = 2` does not satisfy `2^4 + 2 ≤ 3^v`). -/
example : ∀ c, ¬ InA c 30 :=
  centre_block (L := 4) (v := 3) (r := 1) (by decide) (by decide) (by decide) (by decide) (by decide)

example : InA 2 12 := ⟨[2, 2], by decide, by decide, by decide⟩

/-! ## Round 25 (A552): the First-shell lemma, necessary direction

Paper (A531): for `q` in block `L` with `q + B_v = 2^L + 3^v r` and `3^v < 2^L < 3·3^v`, membership forces `ν = 0` and a
tail cap `≤ 2`.  Formalising it showed that the paper statement is false at the single point `(v, L) = (1, 3)`:
there the cap can be 3 (`28 = mOf [3, 3]`, `r = 7`) and `ν = 2` occurs (`13 = mOf [1, 1, 1]`, `r = 2`, because
`2^L + 1 = 3^(v+1)`).  The hypotheses `9 ≤ 3^v` and `2^L + 2 ≤ 3^(v+1)` used below both exclude that point; an
independent numerical audit (A563) found that `2^L + 2 ≤ 3^(v+1)` alone already suffices (not proved here). -/

theorem cOf_ge (l : List Nat) (ℓ : Nat) (h : ∀ x ∈ l, ℓ ≤ x) : 2 ^ ℓ * Bq l.length ≤ cOf l := by
  induction l with
  | nil => simp [cOf, Bq]
  | cons a t ih =>
    have h2 : 2 ^ ℓ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (h a (by simp))
    have iht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [cOf, Bq, List.length_cons]
    have e : 2 ^ ℓ * (3 * Bq t.length + 1) = 3 * (2 ^ ℓ * Bq t.length) + 2 ^ ℓ := by ring
    rw [e]; omega

theorem cOf_even (l : List Nat) (h : ∀ x ∈ l, 1 ≤ x) : cOf l % 2 = 0 := by
  induction l with
  | nil => simp [cOf]
  | cons a t ih =>
    have ha : 1 ≤ a := h a (by simp)
    have h2 : 2 ^ a % 2 = 0 := by
      obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      rw [Nat.pow_succ]; omega
    have iht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [cOf]; omega

theorem three_pow_odd (v : Nat) : 3 ^ v % 2 = 1 := by
  induction v with
  | zero => simp
  | succ v ih => rw [Nat.pow_succ]; omega

theorem InA.mono {c c' q : Nat} (h : InA c q) (hc : c ≤ c') : InA c' q := by
  obtain ⟨w, hw, hb, rfl⟩ := h
  exact ⟨w, hw, fun x hx => Nat.le_trans (hb x hx) hc, rfl⟩

theorem InA.zero {t : Nat} (h : InA 0 t) : t = 0 := by
  obtain ⟨m, _, hb, rfl⟩ := h
  rcases Nat.eq_zero_or_pos (mOf m) with h0 | h0
  · exact h0
  · obtain ⟨x, hx, hx1⟩ := mOf_pos_exists m h0
    have := hb x hx
    omega

/-- **First-shell lemma, necessary direction.** -/
theorem first_shell_mp {L v r q c : Nat} (hlt : q + 1 < 2 ^ (L + 2)) (hcls : (q + 1) % 3 = 2 ^ L % 3)
    (hv : 9 ≤ 3 ^ v) (h2 : 2 ^ L + 2 ≤ 3 ^ (v + 1)) (hq : q + Bq v = 2 ^ L + 3 ^ v * r) (hA : InA c q) :
    InA 2 r := by
  obtain ⟨w, hw, _, rfl⟩ := hA
  have hAL : InA L (mOf w) := ⟨w, hw, block_bound w hw L hlt hcls, rfl⟩
  have hq' : mOf w + Bq v + 3 ^ v * 0 = 2 ^ L + 3 ^ v * r := by rw [Nat.mul_zero, Nat.add_zero]; exact hq
  obtain ⟨ν, ℓ, C, t, hℓ, hh, hC, ht, hts⟩ := criterion_mp hAL hq'
  obtain ⟨l, hl, hlp, hlb, hlc⟩ := hh
  have hB := two_Bq v
  have hge := cOf_ge l ℓ (fun x hx => (hlb x hx).1)
  rw [hl, hlc] at hge
  rw [Nat.pow_succ] at h2
  rcases Nat.lt_or_ge ν 3 with h3 | h3
  · have hcases : ν = 0 ∨ ν = 1 ∨ ν = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · -- ν = 0: the head is 2^L and the cap is ≤ 2
      rw [Nat.mul_zero, Nat.add_zero] at hC
      have hℓ2 : ℓ ≤ 2 := by
        rcases Nat.lt_or_ge ℓ 3 with h | h
        · omega
        · have h8 : 8 ≤ 2 ^ ℓ := by
            have := Nat.pow_le_pow_right (by decide : 0 < 2) h
            simpa using this
          have := Nat.mul_le_mul_right (Bq v) h8
          omega
      have htr : t = r := by omega
      rw [htr] at ht
      exact ht.mono hℓ2
    · -- ν = 1: the head 2^L − 3^v is odd, so ℓ = 0 and the tail is 0
      exfalso
      rw [Nat.mul_one] at hC
      rcases Nat.eq_zero_or_pos ℓ with h0 | h0
      · rw [h0] at ht
        have := ht.zero
        omega
      · have hev := cOf_even l (fun x hx => Nat.le_trans h0 (hlb x hx).1)
        rw [hlc] at hev
        have hodd := three_pow_odd v
        have hLe : 2 ^ L % 2 = 0 := by
          cases L with
          | zero => rw [Nat.pow_zero] at hC; omega
          | succ k => rw [Nat.pow_succ]; omega
        omega
    · -- ν = 2: the head 2^L − 2·3^v is below 3^v − 1, so ℓ = 0 and the tail is 0
      exfalso
      rcases Nat.eq_zero_or_pos ℓ with h0 | h0
      · rw [h0] at ht
        have := ht.zero
        omega
      · have h2' : 2 ≤ 2 ^ ℓ := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) h0
          simpa using this
        have := Nat.mul_le_mul_right (Bq v) h2'
        omega
  · exfalso
    have := Nat.mul_le_mul_left (3 ^ v) h3
    omega

/-- Corollary: explicit first-shell holes.  If `r ∉ A_2` then `q = 2^L − B_v + 3^v r` is in no `A_c`. -/
theorem first_shell_hole {L v r q : Nat} (hlt : q + 1 < 2 ^ (L + 2)) (hcls : (q + 1) % 3 = 2 ^ L % 3)
    (hv : 9 ≤ 3 ^ v) (h2 : 2 ^ L + 2 ≤ 3 ^ (v + 1)) (hq : q + Bq v = 2 ^ L + 3 ^ v * r) (hr : ¬ InA 2 r) :
    ∀ c, ¬ InA c q := fun _ hA => hr (first_shell_mp hlt hcls hv h2 hq hA)

/-- The two exceptional members that make the extra hypotheses necessary (`(v, L) = (1, 3)`). -/
example : InA 3 28 := ⟨[3, 3], by decide, by decide, by decide⟩
example : InA 1 13 := ⟨[1, 1, 1], by decide, by decide, by decide⟩

#print axioms first_shell_mp
#print axioms first_shell_hole

/-! ## Round 26 (A553): the shell lemma in every shell, the second shell, the dual recursion N2, an explicit hole family

`shell_mp`: for `q` in block `L` with `q + B_v = 2^L + 3^v r`, membership gives `ν`, `ℓ ≤ L` with the size bound
`2^ℓ B_v + 3^v ν ≤ 2^L`, the divisibility `2^ℓ ∣ ν` (so `ν = 2^ℓ μ`) and `ν + r ∈ A_ℓ`.  This is the necessary direction
of the shell criterion with all its arithmetic side conditions, valid in every shell. -/

theorem cOf_dvd (l : List Nat) (ℓ : Nat) (h : ∀ x ∈ l, ℓ ≤ x) : 2 ^ ℓ ∣ cOf l := by
  induction l with
  | nil => simp [cOf]
  | cons a t ih =>
    simp only [cOf]
    exact Nat.dvd_add (Nat.dvd_trans (ih (fun x hx => h x (List.mem_cons_of_mem _ hx))) (Nat.dvd_mul_left _ _))
      (Nat.pow_dvd_pow 2 (h a (by simp)))

/-- **Shell lemma, necessary direction, all shells.** -/
theorem shell_mp {L v r q c : Nat} (hlt : q + 1 < 2 ^ (L + 2)) (hcls : (q + 1) % 3 = 2 ^ L % 3)
    (hq : q + Bq v = 2 ^ L + 3 ^ v * r) (hA : InA c q) :
    ∃ ν ℓ, ℓ ≤ L ∧ 2 ^ ℓ * Bq v + 3 ^ v * ν ≤ 2 ^ L ∧ 2 ^ ℓ ∣ ν ∧ InA ℓ (ν + r) := by
  obtain ⟨w, hw, _, rfl⟩ := hA
  have hAL : InA L (mOf w) := ⟨w, hw, block_bound w hw L hlt hcls, rfl⟩
  have hq' : mOf w + Bq v + 3 ^ v * 0 = 2 ^ L + 3 ^ v * r := by rw [Nat.mul_zero, Nat.add_zero]; exact hq
  obtain ⟨ν, ℓ, C, t, hℓ, hh, hC, ht, hts⟩ := criterion_mp hAL hq'
  obtain ⟨l, hl, hlp, hlb, hlc⟩ := hh
  have hge := cOf_ge l ℓ (fun x hx => (hlb x hx).1)
  rw [hl, hlc] at hge
  have hdC : 2 ^ ℓ ∣ C := by rw [← hlc]; exact cOf_dvd l ℓ (fun x hx => (hlb x hx).1)
  have hdL : 2 ^ ℓ ∣ 2 ^ L := Nat.pow_dvd_pow 2 hℓ
  have hd3 : 2 ^ ℓ ∣ 3 ^ v * ν := by rw [← hC] at hdL; exact (Nat.dvd_add_right hdC).mp hdL
  have hdν : 2 ^ ℓ ∣ ν := Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow ℓ v (by decide)) hd3
  refine ⟨ν, ℓ, hℓ, by omega, hdν, ?_⟩
  have htν : t = ν + r := by omega
  rw [← htν]; exact ht

/-- **Ascent lemma, necessary direction** (A534): if no admissible `(ν, ℓ)` has `ν + r ∈ A_ℓ`, then `q` is a hole. -/
theorem ascent_hole {L v r q : Nat} (hlt : q + 1 < 2 ^ (L + 2)) (hcls : (q + 1) % 3 = 2 ^ L % 3)
    (hq : q + Bq v = 2 ^ L + 3 ^ v * r)
    (hno : ∀ ν ℓ, ℓ ≤ L → 2 ^ ℓ * Bq v + 3 ^ v * ν ≤ 2 ^ L → 2 ^ ℓ ∣ ν → ¬ InA ℓ (ν + r)) : ∀ c, ¬ InA c q := by
  intro c hA
  obtain ⟨ν, ℓ, h1, h2, h3, h4⟩ := shell_mp hlt hcls hq hA
  exact hno ν ℓ h1 h2 h3 h4

/-- **Second-shell lemma, necessary direction** (A532): for `2^L < 9·3^v` only `ν ≤ 8` and caps `ℓ ≤ 4` occur. -/
theorem second_shell_mp {L v r q c : Nat} (hlt : q + 1 < 2 ^ (L + 2)) (hcls : (q + 1) % 3 = 2 ^ L % 3)
    (hv : 3 ≤ 3 ^ v) (h9 : 2 ^ L < 9 * 3 ^ v) (hq : q + Bq v = 2 ^ L + 3 ^ v * r) (hA : InA c q) :
    ∃ ν ℓ, ν ≤ 8 ∧ ℓ ≤ 4 ∧ 2 ^ ℓ ∣ ν ∧ 2 ^ ℓ * Bq v + 3 ^ v * ν ≤ 2 ^ L ∧ InA ℓ (ν + r) := by
  obtain ⟨ν, ℓ, _, hsz, hd, hin⟩ := shell_mp hlt hcls hq hA
  have hB := two_Bq v
  refine ⟨ν, ℓ, ?_, ?_, hd, hsz, hin⟩
  · rcases Nat.lt_or_ge ν 9 with h | h
    · omega
    · have := Nat.mul_le_mul_left (3 ^ v) h
      omega
  · rcases Nat.lt_or_ge ℓ 5 with h | h
    · omega
    · have h32 : 32 ≤ 2 ^ ℓ := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) h
        simpa using this
      have := Nat.mul_le_mul_right (Bq v) h32
      omega

/-- **N2, the dual (3-adic) recursion** (A528). -/
theorem inA_iff (c q : Nat) :
    InA c q ↔ q = 0 ∨ ∃ l q', 1 ≤ l ∧ l ≤ c ∧ InA l q' ∧ q = 3 * q' + (2 ^ l - 1) := by
  constructor
  · rintro ⟨w, hw, hb, rfl⟩
    cases w with
    | nil => left; rfl
    | cons h t =>
      rcases Nat.eq_zero_or_pos h with h0 | h0
      · left
        have hz : InA 0 (mOf (h :: t)) := ⟨h :: t, hw, (fun x hx => by
            rcases List.mem_cons.mp hx with e | e
            · omega
            · have := List.rel_of_pairwise_cons hw e
              omega), rfl⟩
        exact hz.zero
      · right
        exact ⟨h, mOf t, h0, hb h (by simp),
          ⟨t, hw.of_cons, fun x hx => List.rel_of_pairwise_cons hw hx, rfl⟩, rfl⟩
  · rintro (rfl | ⟨l, q', h1, hlc, ⟨w, hw, hb, rfl⟩, rfl⟩)
    · exact ⟨[], List.Pairwise.nil, (by intro x hx; cases hx), rfl⟩
    · exact ⟨l :: w, List.pairwise_cons.mpr ⟨fun a ha => hb a ha, hw⟩, (fun x hx => by
          rcases List.mem_cons.mp hx with e | e
          · omega
          · exact Nat.le_trans (hb x e) hlc), rfl⟩

theorem not_inA_one_two : ¬ InA 1 2 := by
  intro h
  rcases (inA_iff 1 2).mp h with h0 | ⟨l, q', h1, hl, _, he⟩
  · omega
  · have hl1 : l = 1 := by omega
    subst hl1
    have e : 2 ^ 1 - 1 = 1 := by decide
    rw [e] at he; omega

theorem not_inA_two_seven : ¬ InA 2 7 := by
  intro h
  rcases (inA_iff 2 7).mp h with h0 | ⟨l, q', h1, hl, hq', he⟩
  · omega
  · have hl12 : l = 1 ∨ l = 2 := by omega
    rcases hl12 with rfl | rfl
    · have e : 2 ^ 1 - 1 = 1 := by decide
      rw [e] at he
      have hq2 : q' = 2 := by omega
      subst hq2
      exact not_inA_one_two hq'
    · have e : 2 ^ 2 - 1 = 3 := by decide
      rw [e] at he; omega

/-- **A family of non-trivial holes**: `q = 2^L − B_v + 7·3^v` (`t = 13`), whenever `v ≥ 2`, `2^L + 2 ≤ 3^(v+1)` and `q`
lies in block `L`.  The hypotheses force `(13/6)·3^v < 2^L ≤ 3^(v+1) − 2`, so each `v` has at most one `L` and many have
none (valid `(L, v)`: `(6,3), (11,6), (14,8), (17,10), (19,11), …`).  That infinitely many `v` qualify is NOT proved here;
`hole_in_every_block` (`LightIndex.lean`) is the machine-checked statement that there are infinitely many non-trivial holes. -/
theorem hole_family_seven {L v q : Nat} (hlt : q + 1 < 2 ^ (L + 2)) (hcls : (q + 1) % 3 = 2 ^ L % 3)
    (hv : 9 ≤ 3 ^ v) (h2 : 2 ^ L + 2 ≤ 3 ^ (v + 1)) (hq : q + Bq v = 2 ^ L + 3 ^ v * 7) : ∀ c, ¬ InA c q :=
  first_shell_hole hlt hcls hv h2 hq not_inA_two_seven

/-- Control instance of the family: `L = 6`, `v = 3`: `q = 64 − 13 + 189 = 240` is in block 6
(`241 < 256`, `241 % 3 = 1 = 64 % 3`) and is a hole.  (The hypotheses are checked by `decide`; an instance that violates
`2^L + 2 ≤ 3^(v+1)`, e.g. `L = 8`, `v = 4`, is rejected by the kernel.) -/
example : ∀ c, ¬ InA c 240 :=
  hole_family_seven (L := 6) (v := 3) (by decide) (by decide) (by decide) (by decide) (by decide)

#print axioms shell_mp
#print axioms second_shell_mp
#print axioms inA_iff
#print axioms hole_family_seven

/-! ## Round 27 (A554): a decidable membership test

`memA f c q` runs the dual recursion N2 with fuel `f`; for `q ≤ f` it decides `InA c q`.  Concrete membership and
non-membership then reduce to `decide`. -/

/-- Fuel-bounded membership test following N2. -/
def memA : Nat → Nat → Nat → Bool
  | 0, _, q => decide (q = 0)
  | f + 1, c, q => decide (q = 0) ||
      (List.range (c + 1)).any fun l =>
        decide (1 ≤ l ∧ 2 ^ l - 1 ≤ q ∧ (q - (2 ^ l - 1)) % 3 = 0) && memA f l ((q - (2 ^ l - 1)) / 3)

theorem memA_sound : ∀ (f c q : Nat), memA f c q = true → InA c q := by
  intro f
  induction f with
  | zero =>
    intro c q h
    simp only [memA, decide_eq_true_eq] at h
    exact (inA_iff c q).mpr (Or.inl h)
  | succ f ih =>
    intro c q h
    simp only [memA, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, List.mem_range] at h
    rcases h with h | ⟨l, hl, ⟨h1, h2, h3⟩, h4⟩
    · exact (inA_iff c q).mpr (Or.inl h)
    · exact (inA_iff c q).mpr (Or.inr ⟨l, (q - (2 ^ l - 1)) / 3, h1, by omega, ih _ _ h4, by omega⟩)

theorem memA_complete : ∀ (f c q : Nat), q ≤ f → InA c q → memA f c q = true := by
  intro f
  induction f with
  | zero =>
    intro c q hq _
    have : q = 0 := by omega
    subst this
    simp [memA]
  | succ f ih =>
    intro c q hq hA
    simp only [memA, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, List.mem_range]
    rcases (inA_iff c q).mp hA with h0 | ⟨l, q', h1, hlc, hq', rfl⟩
    · exact Or.inl h0
    · right
      have h2l : 2 ≤ 2 ^ l := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) h1
        simpa using this
      have e : (3 * q' + (2 ^ l - 1) - (2 ^ l - 1)) / 3 = q' := by omega
      refine ⟨l, by omega, ⟨h1, by omega, by omega⟩, ?_⟩
      rw [e]
      exact ih l q' (by omega) hq'

/-- **Decision procedure**: for `q ≤ f`, `memA f c q = true ↔ InA c q`. -/
theorem memA_iff {f c q : Nat} (hf : q ≤ f) : memA f c q = true ↔ InA c q :=
  ⟨memA_sound f c q, memA_complete f c q hf⟩

theorem not_inA_of_memA {f c q : Nat} (hf : q ≤ f) (h : memA f c q = false) : ¬ InA c q := by
  intro hA
  rw [memA_complete f c q hf hA] at h
  exact Bool.noConfusion h

/-! ### Machine checks of the paper tables (§363, §365) -/

/-- `A_1 ∩ [0, 45)`, `A_2 ∩ [0, 32)` and `A_4 ∩ [0, 27)`. -/
example : (List.range 45).filter (fun r => memA 45 1 r) = [0, 1, 4, 13, 40] := by decide
example : (List.range 32).filter (fun r => memA 32 2 r) = [0, 1, 3, 4, 6, 12, 13, 15, 21] := by decide
example : (List.range 27).filter (fun r => memA 27 4 r) = [0, 1, 3, 4, 6, 7, 10, 12, 13, 15, 16, 18, 19, 21, 24, 25] := by
  decide

/-- **A machine-checked second-shell hole**: `q = 2^11 − B_5 + 22·3^5 = 7273` (block 11, `v = 5`, `r = 22`). -/
theorem hole_7273 : ∀ c, ¬ InA c 7273 := by
  refine ascent_hole (L := 11) (v := 5) (r := 22) (by decide) (by decide) (by decide) ?_
  intro ν ℓ _ hsz hd
  have hB : Bq 5 = 121 := by decide
  have h3 : 3 ^ 5 = 243 := by decide
  have h2 : 2 ^ 11 = 2048 := by decide
  rw [hB, h3, h2] at hsz
  have hν : ν ≤ 8 := by omega
  have hℓ : ℓ ≤ 4 := by
    rcases Nat.lt_or_ge ℓ 5 with h | h
    · omega
    · have h32 : 32 ≤ 2 ^ ℓ := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) h
        simpa using this
      omega
  have hℓ' : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3 ∨ ℓ = 4 := by omega
  have hν' : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 ∨ ν = 4 ∨ ν = 5 ∨ ν = 6 ∨ ν = 7 ∨ ν = 8 := by omega
  rcases hℓ' with rfl | rfl | rfl | rfl | rfl <;>
    rcases hν' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact not_inA_of_memA (f := 30) (by decide) (by decide)
      | (exfalso; revert hd; decide)

#print axioms memA_iff
#print axioms hole_7273

/-! ## Round 28 (A555): the reach identity

`Steps n m v H`: `m` is reached from `n` in the forward relaxed game (`x ↦ 3x + 1` for any `x`, `x ↦ x/2` for even `x`)
with exactly `v` triplings and `H` halvings.  Identity: `Steps n m v H` iff there is a non-increasing staircase `l` of
length `v` with exponents `≤ H` and `3^v n + cOf l = 2^H m`.  (`l_i` = number of halvings before the `(v − i)`-th tripling.) -/

inductive Steps : Nat → Nat → Nat → Nat → Prop
  | refl (n : Nat) : Steps n n 0 0
  | triple {n m v H : Nat} : Steps (3 * n + 1) m v H → Steps n m (v + 1) H
  | half {n m v H : Nat} : n % 2 = 0 → Steps (n / 2) m v H → Steps n m v (H + 1)

theorem Steps.trans {a b c v H v' H' : Nat} (h1 : Steps a b v H) (h2 : Steps b c v' H') :
    Steps a c (v + v') (H + H') := by
  induction h1 with
  | refl n => simpa using h2
  | triple _ ih =>
    have h3 := Steps.triple (ih h2)
    rw [Nat.add_right_comm]; exact h3
  | half hpar _ ih =>
    have h3 := Steps.half hpar (ih h2)
    rw [Nat.add_right_comm]; exact h3

theorem steps_halve : ∀ (k m : Nat), Steps (2 ^ k * m) m 0 k := by
  intro k
  induction k with
  | zero => intro m; simpa using Steps.refl m
  | succ k ih =>
    intro m
    have e : 2 ^ (k + 1) * m = 2 * (2 ^ k * m) := by rw [Nat.pow_succ]; ring
    rw [e]
    refine Steps.half (Nat.mul_mod_right 2 _) ?_
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact ih m

/-- A path gives a staircase. -/
theorem steps_staircase {n m v H : Nat} (h : Steps n m v H) :
    ∃ l : List Nat, l.length = v ∧ l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, x ≤ H) ∧ 3 ^ v * n + cOf l = 2 ^ H * m := by
  induction h with
  | refl n => exact ⟨[], rfl, List.Pairwise.nil, (by intro x hx; cases hx), by simp [cOf]⟩
  | @triple n m v H _ ih =>
    obtain ⟨l, hl, hp, hb, he⟩ := ih
    refine ⟨l ++ [0], by simp [hl], ?_, ?_, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨hp, List.pairwise_singleton _ _, fun a _ b hb' => ?_⟩
      have := List.mem_singleton.mp hb'
      omega
    · intro x hx
      rcases List.mem_append.mp hx with h1 | h1
      · exact hb x h1
      · have := List.mem_singleton.mp h1
        omega
    · have e1 : 3 ^ v * (3 * n + 1) = 3 ^ (v + 1) * n + 3 ^ v := by rw [Nat.pow_succ]; ring
      have e2 : cOf (l ++ [0]) = cOf l + 3 ^ v := by rw [cOf_append, hl]; simp [cOf]
      rw [e1] at he; rw [e2]; omega
  | @half n m v H hpar _ ih =>
    obtain ⟨l, hl, hp, hb, he⟩ := ih
    refine ⟨l.map (· + 1), by simp [hl], ?_, ?_, ?_⟩
    · exact hp.map _ (fun a b hab => Nat.add_le_add_right hab 1)
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have := hb y hy
      omega
    · have h2 : n = 2 * (n / 2) := by omega
      have e1 : 3 ^ v * n = 2 * (3 ^ v * (n / 2)) := by
        calc 3 ^ v * n = 3 ^ v * (2 * (n / 2)) := by rw [← h2]
          _ = 2 * (3 ^ v * (n / 2)) := by ring
      have e2 : 2 ^ (H + 1) * m = 2 * (2 ^ H * m) := by rw [Nat.pow_succ]; ring
      have e3 : cOf (l.map (· + 1)) = 2 * cOf l := by rw [cOf_map_add]; simp
      rw [e1, e2, e3]; omega

/-- A staircase gives a path (induction on the staircase with the multiplier `m`, as in `no_neg_shadow`). -/
theorem staircase_steps : ∀ (l : List Nat), l.Pairwise (· ≥ ·) → ∀ (n H m : Nat), (∀ x ∈ l, x ≤ H) →
    3 ^ l.length * n + cOf l = 2 ^ H * m → Steps n m l.length H := by
  intro l
  induction l with
  | nil =>
    intro _ n H m _ he
    simp only [cOf, List.length_nil, Nat.pow_zero, Nat.one_mul, Nat.add_zero] at he
    rw [he]; exact steps_halve H m
  | cons h t ih =>
    intro hp n H m hb he
    have hh : h ≤ H := hb h (by simp)
    have ht : t.Pairwise (· ≥ ·) := hp.of_cons
    have hbt : ∀ x ∈ t, x ≤ h := fun x hx => List.rel_of_pairwise_cons hp hx
    simp only [cOf, List.length_cons] at he
    have hpow : 2 ^ H = 2 ^ h * 2 ^ (H - h) := by
      rw [← Nat.pow_add]; congr 1; omega
    have e0 : 2 ^ H * m = 2 ^ h * (2 ^ (H - h) * m) := by rw [hpow]; ring
    have e3 : 3 ^ (t.length + 1) * n = 3 * (3 ^ t.length * n) := by rw [Nat.pow_succ]; ring
    have h1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    rw [e0, e3] at he
    generalize hK : 2 ^ (H - h) * m = K at he
    have hK1 : 1 ≤ K := by
      rcases Nat.eq_zero_or_pos K with hz | hz
      · rw [hz, Nat.mul_zero] at he; omega
      · exact hz
    have e6 : 2 ^ h * K = 2 ^ h * (K - 1) + 2 ^ h := by
      have hk : K = (K - 1) + 1 := by omega
      calc 2 ^ h * K = 2 ^ h * ((K - 1) + 1) := by rw [← hk]
        _ = 2 ^ h * (K - 1) + 2 ^ h := by ring
    have hdvd3 : 2 ^ h ∣ 3 * (3 ^ t.length * n + cOf t) := ⟨K - 1, by rw [e6] at he; omega⟩
    have hdvd : 2 ^ h ∣ 3 ^ t.length * n + cOf t :=
      Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow_left h (by decide)) hdvd3
    obtain ⟨x, hx⟩ := hdvd
    have hstep1 : Steps n x t.length h := ih ht n h x hbt hx
    have h3x : 3 * x + 1 = K := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ h from h1)
      have e7 : 2 ^ h * (3 * x + 1) = 3 * (2 ^ h * x) + 2 ^ h := by ring
      rw [e7, ← hx]; omega
    have hstep2 : Steps x m 1 (H - h) := by
      refine Steps.triple ?_
      rw [h3x, ← hK]; exact steps_halve (H - h) m
    have hcomb := hstep1.trans hstep2
    have eH : h + (H - h) = H := by omega
    rw [eH] at hcomb
    exact hcomb

/-- **Reach identity** (A530 in path form): `n` reaches `m` with `v` triplings and `H` halvings iff
`3^v n + c = 2^H m` for a staircase `c` of length `v` with exponents `≤ H`. -/
theorem reach_identity (n m v H : Nat) :
    Steps n m v H ↔
      ∃ l : List Nat, l.length = v ∧ l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, x ≤ H) ∧ 3 ^ v * n + cOf l = 2 ^ H * m := by
  constructor
  · exact steps_staircase
  · rintro ⟨l, rfl, hp, hb, he⟩
    exact staircase_steps l hp n H m hb he

/-- Control: `5 → 16 → 8 → 4 → 2 → 1` (1 tripling, 4 halvings) and the loop `1 → 4 → 2 → 1`. -/
example : Steps 5 1 1 4 := (reach_identity 5 1 1 4).mpr ⟨[0], rfl, by decide, by decide, by decide⟩
example : Steps 1 1 1 2 := (reach_identity 1 1 1 2).mpr ⟨[0], rfl, by decide, by decide, by decide⟩

#print axioms reach_identity

end RelaxedCollatz.Hole35Light
