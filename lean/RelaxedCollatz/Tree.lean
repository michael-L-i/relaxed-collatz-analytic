import RelaxedCollatz.Structure

/-!
# An explicit tree of reachable numbers

Nodes are odd numbers `a ≥ 5` not divisible by `3`.  Each node has four
children `(2 ^ i * a - 1) / 3`, for the two exponents `i ∈ [2, 7]` with
`2 ^ i * a ≡ 4, 7 mod 9` and the same two exponents plus `6`.  Children are
again nodes, are larger than the parent, and different paths end at different
numbers.  This is the combinatorial input for the counting theorem.
-/

namespace RelaxedCollatz

/-- Nodes of the tree. -/
def Good (a : ℕ) : Prop := a % 2 = 1 ∧ a % 3 ≠ 0 ∧ 5 ≤ a

/-- The smaller admissible exponent in `[2, 7]`. -/
def lo (a : ℕ) : ℕ :=
  if a % 9 = 1 then 2 else if a % 9 = 2 then 3 else if a % 9 = 4 then 2
  else if a % 9 = 5 then 3 else if a % 9 = 7 then 4 else 5

/-- The larger admissible exponent in `[2, 7]`. -/
def hi (a : ℕ) : ℕ :=
  if a % 9 = 1 then 4 else if a % 9 = 2 then 7 else if a % 9 = 4 then 6
  else if a % 9 = 5 then 5 else if a % 9 = 7 then 6 else 7

/-- The four exponents used at a node. -/
def ex (a : ℕ) (ε : Fin 4) : ℕ :=
  if ε = 0 then lo a else if ε = 1 then hi a else if ε = 2 then lo a + 6 else hi a + 6

/-- The child of `a` with exponent `i`. -/
def child (a i : ℕ) : ℕ := (2 ^ i * a - 1) / 3

theorem lo_hi_spec {a : ℕ} (h : a % 3 ≠ 0) :
    2 ≤ lo a ∧ lo a < hi a ∧ hi a < lo a + 6 ∧ lo a ≤ 5 ∧ hi a ≤ 7 ∧
    ((2 ^ lo a * a) % 9 = 4 ∨ (2 ^ lo a * a) % 9 = 7) ∧
    ((2 ^ hi a * a) % 9 = 4 ∨ (2 ^ hi a * a) % 9 = 7) := by
  rcases (by omega : a % 9 = 1 ∨ a % 9 = 2 ∨ a % 9 = 4 ∨ a % 9 = 5 ∨ a % 9 = 7 ∨ a % 9 = 8)
    with h9 | h9 | h9 | h9 | h9 | h9 <;>
  · simp only [lo, hi, h9]
    norm_num
    omega

theorem ex_spec {a : ℕ} (h : a % 3 ≠ 0) (ε : Fin 4) :
    2 ≤ ex a ε ∧ ((2 ^ ex a ε * a) % 9 = 4 ∨ (2 ^ ex a ε * a) % 9 = 7) := by
  obtain ⟨h2, _, _, _, _, hl, hh⟩ := lo_hi_spec h
  have e6 : ∀ i : ℕ, (2 ^ (i + 6) * a) % 9 = (2 ^ i * a) % 9 := by
    intro i
    have : 2 ^ (i + 6) * a = 2 ^ i * a + 9 * (7 * (2 ^ i * a)) := by rw [pow_add]; ring
    omega
  unfold ex
  split_ifs
  · exact ⟨h2, hl⟩
  · exact ⟨by omega, hh⟩
  · exact ⟨by omega, by rw [e6]; exact hl⟩
  · exact ⟨by omega, by rw [e6]; exact hh⟩

theorem ex_le {a : ℕ} (h : a % 3 ≠ 0) :
    ex a 0 ≤ 5 ∧ ex a 1 ≤ 7 ∧ ex a 2 ≤ 11 ∧ ex a 3 ≤ 13 := by
  obtain ⟨_, _, _, h5, h7, _, _⟩ := lo_hi_spec h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [ex] <;> omega

theorem ex_inj {a : ℕ} (h : a % 3 ≠ 0) {ε ε' : Fin 4} (he : ex a ε = ex a ε') : ε = ε' := by
  obtain ⟨_, h1, h2, _, _, _, _⟩ := lo_hi_spec h
  fin_cases ε <;> fin_cases ε' <;> simp [ex] at he ⊢ <;> omega

section child
variable {a i : ℕ}

theorem child_eq (hm : (2 ^ i * a) % 9 = 4 ∨ (2 ^ i * a) % 9 = 7) :
    3 * child a i + 1 = 2 ^ i * a := by
  unfold child; omega

theorem child_facts (ha : Good a) (hi2 : 2 ≤ i)
    (hm : (2 ^ i * a) % 9 = 4 ∨ (2 ^ i * a) % 9 = 7) :
    Good (child a i) ∧ a < child a i := by
  have he := child_eq hm
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  have h4 : 2 ^ (k + 2) * a = 4 * (2 ^ k * a) := by rw [pow_add]; ring
  have hM : a ≤ 2 ^ k * a := Nat.le_mul_of_pos_left a (by positivity)
  obtain ⟨h1, h3, h5⟩ := ha
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> omega

end child

/-- Follow a list of choices from `a`; the head of the list is the last step. -/
def walk (a : ℕ) : List (Fin 4) → ℕ
  | [] => a
  | ε :: w => child (walk a w) (ex (walk a w) ε)

theorem walk_good {a : ℕ} (ha : Good a) : ∀ w : List (Fin 4), Good (walk a w)
  | [] => ha
  | ε :: w => by
    have hb := walk_good ha w
    obtain ⟨h2, hm⟩ := ex_spec hb.2.1 ε
    exact (child_facts hb h2 hm).1

theorem walk_ge {a : ℕ} (ha : Good a) : ∀ w : List (Fin 4), a ≤ walk a w
  | [] => le_refl a
  | ε :: w => by
    have hb := walk_good ha w
    obtain ⟨h2, hm⟩ := ex_spec hb.2.1 ε
    have := (child_facts hb h2 hm).2
    have := walk_ge ha w
    change a ≤ child (walk a w) (ex (walk a w) ε)
    omega

theorem walk_gt {a : ℕ} (ha : Good a) (ε : Fin 4) (w : List (Fin 4)) : a < walk a (ε :: w) := by
  have hb := walk_good ha w
  obtain ⟨h2, hm⟩ := ex_spec hb.2.1 ε
  have := (child_facts hb h2 hm).2
  have := walk_ge ha w
  change a < child (walk a w) (ex (walk a w) ε)
  omega

theorem walk_append (a : ℕ) (u : List (Fin 4)) :
    ∀ v : List (Fin 4), walk a (v ++ u) = walk (walk a u) v
  | [] => rfl
  | ε :: v => by
    change child (walk a (v ++ u)) (ex (walk a (v ++ u)) ε) = _
    rw [walk_append a u v]; rfl

theorem pow_odd_unique : ∀ (i i' b b' : ℕ), b % 2 = 1 → b' % 2 = 1 →
    2 ^ i * b = 2 ^ i' * b' → i = i' ∧ b = b' := by
  intro i
  induction i with
  | zero =>
    intro i' b b' hb hb' h
    cases i' with
    | zero => simpa using h
    | succ k =>
      have : 2 ^ (k + 1) * b' = 2 * (2 ^ k * b') := by rw [pow_succ]; ring
      simp only [pow_zero, one_mul] at h
      omega
  | succ i ih =>
    intro i' b b' hb hb' h
    cases i' with
    | zero =>
      have : 2 ^ (i + 1) * b = 2 * (2 ^ i * b) := by rw [pow_succ]; ring
      simp only [pow_zero, one_mul] at h
      omega
    | succ k =>
      have e1 : 2 ^ (i + 1) * b = 2 * (2 ^ i * b) := by rw [pow_succ]; ring
      have e2 : 2 ^ (k + 1) * b' = 2 * (2 ^ k * b') := by rw [pow_succ]; ring
      obtain ⟨h1, h2⟩ := ih k b b' hb hb' (by omega)
      exact ⟨by omega, h2⟩

/-- Different paths end at different numbers. -/
theorem walk_inj {a : ℕ} (ha : Good a) :
    ∀ w w' : List (Fin 4), walk a w = walk a w' → w = w' := by
  intro w
  induction w with
  | nil =>
    intro w' h
    cases w' with
    | nil => rfl
    | cons ε u => have := walk_gt ha ε u; change a = _ at h; omega
  | cons ε u ih =>
    intro w' h
    cases w' with
    | nil => have := walk_gt ha ε u; change _ = a at h; omega
    | cons ε' u' =>
      have hb := walk_good ha u
      have hb' := walk_good ha u'
      obtain ⟨_, hm⟩ := ex_spec hb.2.1 ε
      obtain ⟨_, hm'⟩ := ex_spec hb'.2.1 ε'
      have e := child_eq hm
      have e' := child_eq hm'
      change child (walk a u) (ex (walk a u) ε) = child (walk a u') (ex (walk a u') ε') at h
      rw [h] at e
      obtain ⟨hex, hbb⟩ := pow_odd_unique _ _ _ _ hb.1 hb'.1 (e.symm.trans e')
      have hu : u = u' := ih u' hbb
      subst hu
      rw [ex_inj hb.2.1 hex]

/-- Every node of the tree below a reachable node is reachable. -/
theorem walk_reach {a : ℕ} (ha : Good a) (hr : Reach a) : ∀ w : List (Fin 4), Reach (walk a w)
  | [] => hr
  | ε :: w => by
    have hb := walk_good ha w
    obtain ⟨h2, hm⟩ := ex_spec hb.2.1 ε
    have e := child_eq hm
    have hpos := (child_facts hb h2 hm).2
    refine Reach.third (x := child (walk a w) (ex (walk a w) ε)) (by omega) ?_
    rw [e]
    exact (walk_reach ha hr w).two_pow_mul _

end RelaxedCollatz
