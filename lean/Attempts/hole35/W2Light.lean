import Attempts.hole35.DescentLight

/-!
# Track `hole35`, scoped attack round 31 (A558): the open statement W₂ inside the light development

`InFL` and `W2Light` repeat, word for word, the library's `InF` (`Attempts/dbns/Chains.lean`) and `W2`
(`Attempts/hole35/W2.lean`, where `coverage_of_W2 : W2 → RelaxedCoverage` is proved), with this file's `cOf`.

* `w2light_iff_steps` : `W2Light` ⟺ every integer `⌊2^a/3^k⌋` (`k ≥ 9`, `a ≤ 2k`, `2^a mod 3^k ≥ B_k`) reaches 1 with
  exactly `k` triplings and `a` halvings.
* `w2light_iff_inA`   : `W2Light` ⟺ every offset `2^a mod 3^k − B_k` of such a cell is in `A_a` (the cap `a` is not
  restrictive: by `top_le` every exponent of a representation of the offset is `≤ a`; that remark is not a Lean lemma).
* `not_w2light_iff`   : `W2Light` fails iff some such offset is not in `A_a`.

Nothing here proves `W2Light`.
-/

namespace RelaxedCollatz.Hole35Light

/-- Same definition as `RelaxedCollatz.Dbns.InF`. -/
def InFL (a D : Nat) : Prop := ∃ l : List Nat, l.length = a ∧ l.Pairwise (· ≥ ·) ∧ cOf l = D

/-- Same statement as `RelaxedCollatz.Hole35.W2`. -/
def W2Light : Prop :=
  ∀ k a : Nat, 9 ≤ k → a ≤ 2 * k → (3 ^ k - 1) / 2 ≤ 2 ^ a % 3 ^ k → InFL k (2 ^ a % 3 ^ k)

theorem half_eq_Bq (k : Nat) : (3 ^ k - 1) / 2 = Bq k := by
  have := two_Bq k
  omega

theorem two_pow_le_cOf (l : List Nat) : ∀ x ∈ l, 2 ^ x ≤ cOf l := by
  induction l with
  | nil => intro x hx; cases hx
  | cons h t ih =>
    intro x hx
    simp only [cOf]
    rcases List.mem_cons.mp hx with e | e
    · rw [e]; omega
    · have := ih x e
      have h1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
      omega

theorem le_of_two_pow_le {x a : Nat} (h : 2 ^ x ≤ 2 ^ a) : x ≤ a := by
  rcases Nat.lt_or_ge a x with hlt | hge
  · have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) (show a + 1 ≤ x from hlt)
    rw [Nat.pow_succ] at h1
    have h2 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    omega
  · exact hge

/-- A staircase value of the residue is the same as a path of the quotient. -/
theorem inFL_iff_steps (k a : Nat) : InFL k (2 ^ a % 3 ^ k) ↔ Steps (2 ^ a / 3 ^ k) 1 k a := by
  have hdm := Nat.div_add_mod (2 ^ a) (3 ^ k)
  constructor
  · rintro ⟨l, hl, hp, hc⟩
    have hb : ∀ x ∈ l, x ≤ a := fun x hx =>
      le_of_two_pow_le (Nat.le_trans (two_pow_le_cOf l x hx) (by rw [hc]; exact Nat.mod_le _ _))
    have h := staircase_steps l hp (2 ^ a / 3 ^ k) a 1 hb (by rw [hl, hc]; omega)
    rw [hl] at h
    exact h
  · intro h
    obtain ⟨l, hl, hp, _, hc⟩ := steps_staircase h
    exact ⟨l, hl, hp, by omega⟩

/-- **W₂ in path form.** -/
theorem w2light_iff_steps :
    W2Light ↔ ∀ k a : Nat, 9 ≤ k → a ≤ 2 * k → Bq k ≤ 2 ^ a % 3 ^ k → Steps (2 ^ a / 3 ^ k) 1 k a := by
  constructor
  · intro hW k a hk ha hρ
    exact (inFL_iff_steps k a).mp (hW k a hk ha (by rw [half_eq_Bq]; exact hρ))
  · intro hS k a hk ha hρ
    exact (inFL_iff_steps k a).mpr (hS k a hk ha (by rw [← half_eq_Bq]; exact hρ))

/-- **W₂ as hole avoidance.** -/
theorem w2light_iff_inA :
    W2Light ↔ ∀ k a : Nat, 9 ≤ k → a ≤ 2 * k → Bq k ≤ 2 ^ a % 3 ^ k → InA a (2 ^ a % 3 ^ k - Bq k) := by
  rw [w2light_iff_steps]
  constructor
  · intro h k a hk ha hρ
    exact (w2_cell_iff k a hρ).mp (h k a hk ha hρ)
  · intro h k a hk ha hρ
    exact (w2_cell_iff k a hρ).mpr (h k a hk ha hρ)

/-- `W2Light` fails exactly when some cell offset is outside `A_a`. -/
theorem not_w2light_iff :
    ¬ W2Light ↔ ∃ k a : Nat, 9 ≤ k ∧ a ≤ 2 * k ∧ Bq k ≤ 2 ^ a % 3 ^ k ∧ ¬ InA a (2 ^ a % 3 ^ k - Bq k) := by
  rw [w2light_iff_inA]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hne
    apply h
    intro k a hk ha hρ
    apply Classical.byContradiction
    intro hno
    exact hne ⟨k, a, hk, ha, hρ, hno⟩
  · rintro ⟨k, a, hk, ha, hρ, hno⟩ h
    exact hno (h k a hk ha hρ)

#print axioms w2light_iff_steps
#print axioms w2light_iff_inA
#print axioms not_w2light_iff

end RelaxedCollatz.Hole35Light
