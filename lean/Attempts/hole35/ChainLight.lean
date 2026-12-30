import Attempts.hole35.LightIndex

/-!
# Track `hole35`, scoped attack round 39 (A566): the exceptional chain of the length-free staircase set

`C = ⋃_m F_m` (staircase sums of any length; `pow3inf` track).  COMPUTED there (D ≤ 4·10^8) and extended in A565 (to 3·10^13):
the odd numbers prime to 3 outside `C` form one chain `113, 985, 3211, 27875, …`.  Round 39 found the closed form
`D = 2^L + 3^v` with `2^(L+1) + 1 < 3^v < 3·2^L`, and the proof below that EVERY such number is outside `C`
(the `+ 1` matters: `(L, v) = (2, 2)` gives `13 = cOf [0, 0, 0] ∈ F_3`):

* for a length `m ≤ v`: `D = 2^L·1 + 3^m·3^(v−m)` with all exponents `≤ L` contradicts `no_neg_shadow`
  (the top exponent is `≤ L + 1` by size and `≠ L + 1` by its class mod 3);
* for a length `m > v`: `D < B_(v+1) ≤ B_m = min F_m`.

So the exceptional chain is an explicit two-parameter family of non-members (`113 = 2^5 + 3^4`, `985 = 2^8 + 3^6`, …).
The converse (every other odd `D` prime to 3 is in `C`) is open.
-/

namespace RelaxedCollatz.Hole35Light

theorem Bq_mono {a b : ℕ} (h : a ≤ b) : Bq a ≤ Bq b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    rw [this]
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h1 | h1
    · have := ih (by omega)
      have e : Bq (b + 1) = 3 * Bq b + 1 := rfl
      omega
    · have : a = b + 1 := by omega
      rw [this]

/-- **The exceptional chain consists of non-members.** If `2^(L+1) + 1 < 3^v` and `3^v < 3·2^L`, then `2^L + 3^v` is not a
staircase sum of any length. -/
theorem two_pow_add_three_pow_not_stair {L v : ℕ} (h1 : 3 ^ v < 3 * 2 ^ L) (h2 : 2 ^ (L + 1) + 1 < 3 ^ v) :
    ∀ m, ¬ InFL m (2 ^ L + 3 ^ v) := by
  rintro m ⟨l, hlen, hp, hc⟩
  have e2 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
  have hBv := two_Bq v
  rcases Nat.lt_or_ge v m with hm | hm
  · -- m > v: D < B_(v+1) ≤ B_m ≤ cOf l
    have hmono := Bq_mono (show v + 1 ≤ m by omega)
    have hB1 : Bq (v + 1) = 3 * Bq v + 1 := rfl
    have hge := cOf_eq l
    rw [hlen] at hge
    omega
  · -- m ≤ v
    have hv1 : 1 ≤ v := by
      rcases Nat.eq_zero_or_pos v with h0 | h0
      · rw [h0, pow_zero] at h2; omega
      · exact h0
    have h3 : 3 ^ v % 3 = 0 := by
      obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
      rw [pow_succ]; omega
    have hb : ∀ x ∈ l, x ≤ L := by
      cases l with
      | nil => intro x hx; cases hx
      | cons h t =>
        have hh : 2 ^ h ≤ cOf (h :: t) := two_pow_le_cOf (h :: t) h (by simp)
        rw [hc] at hh
        have hhL1 : h ≤ L + 1 := by
          rcases Nat.lt_or_ge h (L + 2) with h4 | h4
          · omega
          · have h5 := Nat.pow_le_pow_right (by norm_num : 0 < 2) h4
            have e3 : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [pow_add]; ring
            omega
        have hmod : 2 ^ h % 3 = 2 ^ L % 3 := by
          simp only [cOf] at hc
          omega
        have hhL : h ≤ L := by
          rcases Nat.lt_or_ge h (L + 1) with h4 | h4
          · omega
          · have e4 : h = L + 1 := by omega
            rw [e4, e2] at hmod
            have := two_pow_mod_three L
            omega
        intro x hx
        rcases List.mem_cons.mp hx with e | e
        · rw [e]; exact hhL
        · exact Nat.le_trans (List.rel_of_pairwise_cons hp e) hhL
    have e5 : 3 ^ v = 3 ^ l.length * 3 ^ (v - m) := by
      rw [hlen, ← pow_add]; congr 1; omega
    have hne := no_neg_shadow l hp L 1 (3 ^ (v - m)) hb (le_refl 1) (Nat.one_le_pow _ _ (by norm_num))
    apply hne
    rw [hc, e5, Nat.mul_one]

/-- The first elements of the chain, as instances. -/
example : ∀ m, ¬ InFL m 113 := two_pow_add_three_pow_not_stair (L := 5) (v := 4) (by decide) (by decide)
example : ∀ m, ¬ InFL m 985 := two_pow_add_three_pow_not_stair (L := 8) (v := 6) (by decide) (by decide)
example : ∀ m, ¬ InFL m 31672885477169 :=
  two_pow_add_three_pow_not_stair (L := 43) (v := 28) (by decide) (by decide)

#print axioms two_pow_add_three_pow_not_stair

/-! ## Round 40 (A567): the chain is infinite -/

/-- Admissible pairs exist at arbitrarily high levels: for every `N` there are `L` and `v ≥ N` with
`2^(L+1) + 1 < 3^v < 3·2^L`.  (From the window lemma with `c = 10`: `10·3^a < 2^h < 11·3^a`, `v = a + 3`.) -/
theorem chain_pairs_unbounded (N : ℕ) : ∃ L v, N ≤ v ∧ 2 ^ (L + 1) + 1 < 3 ^ v ∧ 3 ^ v < 3 * 2 ^ L := by
  obtain ⟨a, h, ha, hlo, hhi⟩ := window_c 10 N (by norm_num)
  have e : 3 ^ (a + 3) = 27 * 3 ^ a := by rw [pow_add]; ring
  have e2 : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ]; ring
  have hpos : 1 ≤ 3 ^ a := Nat.one_le_pow _ _ (by norm_num)
  refine ⟨h, a + 3, by omega, ?_, ?_⟩
  · rw [e, e2]; omega
  · rw [e]; omega

/-- **Infinitely many odd numbers prime to 3 are not staircase sums of any length**: for every `N` there is
`D ≥ N`, odd, not divisible by 3, in no `F_m`. -/
theorem infinitely_many_non_stairs (N : ℕ) :
    ∃ D, N ≤ D ∧ D % 2 = 1 ∧ D % 3 ≠ 0 ∧ ∀ m, ¬ InFL m D := by
  obtain ⟨L, v, hv, h2, h1⟩ := chain_pairs_unbounded (N + 1)
  have hvlt : v < 3 ^ v := Nat.lt_pow_self (by norm_num)
  have hodd := three_pow_odd v
  have h3 : 3 ^ v % 3 = 0 := by
    obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
    rw [pow_succ]; omega
  have hL : 2 ^ L % 2 = 0 := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · rw [h0] at h1 h2
      norm_num at h1 h2
      omega
    · obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
      rw [pow_succ]; omega
  have hmod := two_pow_mod_three L
  exact ⟨2 ^ L + 3 ^ v, by omega, by omega, by omega, two_pow_add_three_pow_not_stair h1 h2⟩

#print axioms infinitely_many_non_stairs

/-! ## Round 41 (A568): a general shape lemma, the bottom-up lemma, and the doubles of the chain -/

/-- **Shape lemma.** A number `X = 2^H + 3^m μ` with `μ ≥ 1` and `X < 2^(H+2)` is not a staircase sum of length `m`. -/
theorem no_stair_shape {H m μ X : ℕ} (hμ : 1 ≤ μ) (hX : X = 2 ^ H + 3 ^ m * μ) (hlt : X < 2 ^ (H + 2)) :
    ¬ InFL m X := by
  rintro ⟨l, hlen, hp, hc⟩
  have hH1 : 1 ≤ 2 ^ H := Nat.one_le_two_pow
  cases l with
  | nil =>
    simp only [cOf] at hc
    rw [hX] at hc
    omega
  | cons h t =>
    have hm1 : m = t.length + 1 := by simp at hlen; omega
    have h3 : (3 ^ m * μ) % 3 = 0 := by
      have e : 3 ^ (t.length + 1) * μ = 3 * (3 ^ t.length * μ) := by rw [pow_succ]; ring
      rw [hm1, e]; omega
    have hh : 2 ^ h ≤ cOf (h :: t) := two_pow_le_cOf _ h (by simp)
    rw [hc] at hh
    have hhH1 : h ≤ H + 1 := by
      rcases Nat.lt_or_ge h (H + 2) with h4 | h4
      · omega
      · have h5 := Nat.pow_le_pow_right (by norm_num : 0 < 2) h4
        omega
    have hmod : 2 ^ h % 3 = 2 ^ H % 3 := by
      have hc' := hc
      simp only [cOf] at hc'
      rw [hX] at hc'
      omega
    have hhH : h ≤ H := by
      rcases Nat.lt_or_ge h (H + 1) with h4 | h4
      · omega
      · have e4 : h = H + 1 := by omega
        rw [e4, pow_succ] at hmod
        have := two_pow_mod_three H
        omega
    have hb : ∀ x ∈ h :: t, x ≤ H := by
      intro x hx
      rcases List.mem_cons.mp hx with e | e
      · rw [e]; exact hhH
      · exact Nat.le_trans (List.rel_of_pairwise_cons hp e) hhH
    have hne := no_neg_shadow (h :: t) hp H 1 μ hb (le_refl 1) hμ
    apply hne
    rw [hc, hlen, Nat.mul_one]
    exact hX

/-- **Bottom-up lemma** (the library's `inF_succ_iff`, one direction): a staircase of length `n + 1` is
`2^ℓ (z + 3^n)` for a staircase `z` of length `n`. -/
theorem inFL_succ {n X : ℕ} (h : InFL (n + 1) X) : ∃ ℓ z, InFL n z ∧ X = 2 ^ ℓ * (z + 3 ^ n) := by
  obtain ⟨l, hlen, hp, hc⟩ := h
  have hne : l ≠ [] := by
    intro h0
    rw [h0] at hlen
    simp at hlen
  have hsplit := List.dropLast_concat_getLast hne
  have hlen' : l.dropLast.length = n := by rw [List.length_dropLast, hlen]; omega
  rw [← hsplit] at hp hc
  have hpw := List.pairwise_append.mp hp
  have hge : ∀ x ∈ l.dropLast, l.getLast hne ≤ x := fun x hx => hpw.2.2 x hx _ (by simp)
  rw [cOf_append, hlen'] at hc
  have hmap : (l.dropLast.map (· - l.getLast hne)).map (· + l.getLast hne) = l.dropLast := by
    rw [List.map_map]
    have : ∀ x ∈ l.dropLast, ((· + l.getLast hne) ∘ (· - l.getLast hne)) x = x := by
      intro x hx
      have := hge x hx
      simp only [Function.comp]
      omega
    rw [List.map_congr_left this, List.map_id']
  have hz : cOf l.dropLast = 2 ^ l.getLast hne * cOf (l.dropLast.map (· - l.getLast hne)) := by
    rw [← cOf_map_add, hmap]
  refine ⟨l.getLast hne, cOf (l.dropLast.map (· - l.getLast hne)), ⟨_, by rw [List.length_map]; exact hlen', ?_, rfl⟩, ?_⟩
  · exact hpw.1.map _ (fun a b hab => Nat.sub_le_sub_right hab _)
  · rw [← hc, hz]
    simp only [cOf]
    ring

/-- **The doubles of the chain are non-members as well.** -/
theorem two_mul_chain_not_stair {L v : ℕ} (h1 : 3 ^ v < 3 * 2 ^ L) (h2 : 2 ^ (L + 1) + 1 < 3 ^ v) :
    ∀ m, ¬ InFL m (2 * (2 ^ L + 3 ^ v)) := by
  intro m hm
  have e2 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
  have e3 : 2 ^ (L + 1 + 2) = 8 * 2 ^ L := by rw [pow_add, pow_add]; ring
  have hBv := two_Bq v
  have hL1 : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · rw [h0] at h1 h2
      norm_num at h1 h2
      omega
    · exact h0
  rcases Nat.lt_or_ge v m with hvm | hvm
  · rcases Nat.lt_or_ge (v + 1) m with hbig | hsmall
    · -- m ≥ v + 2: below the minimum of F_m
      obtain ⟨l, hlen, _, hc⟩ := hm
      have hmono := Bq_mono (show v + 2 ≤ m by omega)
      have hB2 : Bq (v + 2) = 3 * (3 * Bq v + 1) + 1 := rfl
      have hge := cOf_eq l
      rw [hlen] at hge
      omega
    · -- m = v + 1: one bottom-up step
      have hmv : m = v + 1 := by omega
      subst hmv
      obtain ⟨ℓ, z, hz, hX⟩ := inFL_succ hm
      rcases Nat.lt_or_ge ℓ 2 with hℓ | hℓ
      · have hℓc : ℓ = 0 ∨ ℓ = 1 := by omega
        rcases hℓc with rfl | rfl
        · -- z = 2^(L+1) + 3^v
          rw [pow_zero, Nat.one_mul] at hX
          refine no_stair_shape (H := L + 1) (m := v) (μ := 1) (le_refl 1) ?_ ?_ hz
          · rw [Nat.mul_one, e2]; omega
          · rw [e3]; omega
        · -- z = 2^L < B_v
          rw [pow_one] at hX
          obtain ⟨l, hlen, _, hc⟩ := hz
          have hge := cOf_eq l
          rw [hlen] at hge
          omega
      · -- 4 ∣ X is impossible
        obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 2 := ⟨ℓ - 2, by omega⟩
        have e5 : 2 ^ (ℓ' + 2) * (z + 3 ^ v) = 4 * (2 ^ ℓ' * (z + 3 ^ v)) := by rw [pow_add]; ring
        rw [e5] at hX
        have hodd := three_pow_odd v
        have hLe : 2 ^ L % 2 = 0 := by
          obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
          rw [pow_succ]; omega
        omega
  · -- m ≤ v: the shape lemma with H = L + 1
    have e5 : 3 ^ v = 3 ^ m * 3 ^ (v - m) := by rw [← pow_add]; congr 1; omega
    refine no_stair_shape (H := L + 1) (m := m) (μ := 2 * 3 ^ (v - m))
      (by have := Nat.one_le_pow (v - m) 3 (by norm_num); omega) ?_ ?_ hm
    · rw [e2]
      have e6 : 3 ^ m * (2 * 3 ^ (v - m)) = 2 * (3 ^ m * 3 ^ (v - m)) := by ring
      rw [e6, ← e5]; ring
    · rw [e3]; omega

example : ∀ m, ¬ InFL m 226 := two_mul_chain_not_stair (L := 5) (v := 4) (by decide) (by decide)

#print axioms no_stair_shape
#print axioms inFL_succ
#print axioms two_mul_chain_not_stair

/-! ## Round 42 (A569): the quadruples of the chain

For `2^(L+1) + 1 < 3^v < 3·2^L` and `D = 2^L + 3^v`: `4D` is a staircase sum only at length `v + 2`, and
`4D ∈ F_(v+2) ⟺ 2^(L+2) ∈ F_v` — the representations of `4D` are those of `2^(L+2)` of length `v` followed by two
zero exponents.  (`2^(L+2) ∈ F_v` says "0 reaches 1 with `v` triplings and `L + 2` halvings", an edge-type cell.) -/

theorem inFL_snoc_zero {n z : ℕ} (h : InFL n z) : InFL (n + 1) (z + 3 ^ n) := by
  obtain ⟨l, hlen, hp, hc⟩ := h
  refine ⟨l ++ [0], by simp [hlen], ?_, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨hp, List.pairwise_singleton _ _, fun a _ b hb => ?_⟩
    have := List.mem_singleton.mp hb
    omega
  · rw [cOf_append, hlen, hc]; simp [cOf]

/-- The quadruple is a staircase sum at no length other than `v + 2`. -/
theorem four_mul_chain_length {L v m : ℕ} (h1 : 3 ^ v < 3 * 2 ^ L) (h2 : 2 ^ (L + 1) + 1 < 3 ^ v)
    (hm : InFL m (4 * (2 ^ L + 3 ^ v))) : m = v + 2 := by
  have e2 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
  have e3 : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [pow_add]; ring
  have e4 : 2 ^ (L + 2 + 2) = 16 * 2 ^ L := by rw [pow_add, pow_add]; ring
  have e5 : 2 ^ (L + 1 + 2) = 8 * 2 ^ L := by rw [pow_add, pow_add]; ring
  have hBv := two_Bq v
  have hodd := three_pow_odd v
  have hLe : 2 ^ L % 2 = 0 := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · rw [h0] at h1 h2
      norm_num at h1 h2
      omega
    · obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
      rw [pow_succ]; omega
  rcases Nat.lt_or_ge v m with hvm | hvm
  · rcases Nat.lt_or_ge (v + 1) m with hbig | hsmall
    · rcases Nat.lt_or_ge (v + 2) m with hbig2 | hsmall2
      · -- m ≥ v + 3: below the minimum of F_m
        exfalso
        obtain ⟨l, hlen, _, hc⟩ := hm
        have hmono := Bq_mono (show v + 3 ≤ m by omega)
        have hB3 : Bq (v + 3) = 3 * (3 * (3 * Bq v + 1) + 1) + 1 := rfl
        have hge := cOf_eq l
        rw [hlen] at hge
        omega
      · omega
    · -- m = v + 1
      exfalso
      have hmv : m = v + 1 := by omega
      subst hmv
      obtain ⟨ℓ, z, hz, hX⟩ := inFL_succ hm
      rcases Nat.lt_or_ge ℓ 3 with hℓ | hℓ
      · have hℓc : ℓ = 0 ∨ ℓ = 1 ∨ ℓ = 2 := by omega
        rcases hℓc with rfl | rfl | rfl
        · rw [pow_zero, Nat.one_mul] at hX
          refine no_stair_shape (H := L + 2) (m := v) (μ := 3) (by norm_num) ?_ ?_ hz
          · rw [e3]; omega
          · rw [e4]; omega
        · rw [pow_one] at hX
          refine no_stair_shape (H := L + 1) (m := v) (μ := 1) (le_refl 1) ?_ ?_ hz
          · rw [e2, Nat.mul_one]; omega
          · rw [e5]; omega
        · have e6 : (2 : ℕ) ^ 2 = 4 := by norm_num
          rw [e6] at hX
          obtain ⟨l, hlen, _, hc⟩ := hz
          have hge := cOf_eq l
          rw [hlen] at hge
          omega
      · obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 3 := ⟨ℓ - 3, by omega⟩
        have e7 : 2 ^ (ℓ' + 3) * (z + 3 ^ v) = 8 * (2 ^ ℓ' * (z + 3 ^ v)) := by rw [pow_add]; ring
        rw [e7] at hX
        omega
  · -- m ≤ v: the shape lemma with H = L + 2
    exfalso
    have e8 : 3 ^ v = 3 ^ m * 3 ^ (v - m) := by rw [← pow_add]; congr 1; omega
    refine no_stair_shape (H := L + 2) (m := m) (μ := 4 * 3 ^ (v - m))
      (by have := Nat.one_le_pow (v - m) 3 (by norm_num); omega) ?_ ?_ hm
    · rw [e3]
      have e9 : 3 ^ m * (4 * 3 ^ (v - m)) = 4 * (3 ^ m * 3 ^ (v - m)) := by ring
      rw [e9, ← e8]; ring
    · rw [e4]; omega

/-- **The quadruple is a staircase sum iff `2^(L+2) ∈ F_v`.** -/
theorem four_mul_chain_iff {L v : ℕ} (h1 : 3 ^ v < 3 * 2 ^ L) (h2 : 2 ^ (L + 1) + 1 < 3 ^ v) :
    InFL (v + 2) (4 * (2 ^ L + 3 ^ v)) ↔ InFL v (2 ^ (L + 2)) := by
  have e2 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
  have e3 : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [pow_add]; ring
  have e31 : 3 ^ (v + 1) = 3 * 3 ^ v := by rw [pow_succ]; ring
  have hodd := three_pow_odd v
  constructor
  · intro hm
    obtain ⟨ℓ, z, hz, hX⟩ := inFL_succ hm
    rcases Nat.eq_zero_or_pos ℓ with hℓ | hℓ
    · subst hℓ
      rw [pow_zero, Nat.one_mul] at hX
      obtain ⟨ℓ', z', hz', hX'⟩ := inFL_succ hz
      rcases Nat.eq_zero_or_pos ℓ' with hℓ' | hℓ'
      · subst hℓ'
        rw [pow_zero, Nat.one_mul] at hX'
        have hz4 : z' = 2 ^ (L + 2) := by rw [e3]; omega
        rw [← hz4]; exact hz'
      · exfalso
        obtain ⟨k, rfl⟩ : ∃ k, ℓ' = k + 1 := ⟨ℓ' - 1, by omega⟩
        have e7 : 2 ^ (k + 1) * (z' + 3 ^ v) = 2 * (2 ^ k * (z' + 3 ^ v)) := by rw [pow_succ]; ring
        rw [e7] at hX'
        omega
    · exfalso
      have h2pow : 2 ≤ 2 ^ ℓ := by
        have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hℓ
        simpa using this
      have h5 := Nat.mul_le_mul_right (z + 3 ^ (v + 1)) h2pow
      rw [← hX] at h5
      omega
  · intro h
    have h3 := inFL_snoc_zero (inFL_snoc_zero h)
    have e : 2 ^ (L + 2) + 3 ^ v + 3 ^ (v + 1) = 4 * (2 ^ L + 3 ^ v) := by rw [e3, e31]; ring
    rw [e] at h3
    exact h3

/-- Instance: `452 = 4·113` is a staircase sum of length 6, because `2^7 = 128 = cOf [5, 3, 1, 1] ∈ F_4`
(`32 + 3·8 + 9·2 + 27·2`). -/
example : InFL 6 452 :=
  (four_mul_chain_iff (L := 5) (v := 4) (by decide) (by decide)).mpr ⟨[5, 3, 1, 1], by decide, by decide, by decide⟩

#print axioms four_mul_chain_length
#print axioms four_mul_chain_iff

end RelaxedCollatz.Hole35Light
