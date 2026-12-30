import Attempts.hole35.MersenneLight

/-!
# Track `hole35`, scoped attack round 29 (A556): cells of integers ⟷ membership in the stable set

Second light file (imports only `MersenneLight`, hence only `Mathlib.Tactic.Ring`).

* `truncate`      : a member `q < B_(v+1)` has a representation with exactly `v` digits (level bound).
* `cell_inA`      : if `3^v n + B_v + q = 2^H` and `n` reaches 1 with `v` triplings and `H` halvings, then `q ∈ A_H`.
* `cell_iff_inA`  : under the level bound `q < B_(v+1)` this is an equivalence.
* `no_cell_of_hole` : a hole `q` forbids every cell `(v, H)` of every `n` with `3^v n + B_v + q = 2^H`.
* `w2_cell_iff`   : for `ρ = 2^a mod 3^k ≥ B_k`, the integer `⌊2^a/3^k⌋` has the cell `(k, a)` iff `ρ − B_k ∈ A_a`
  (a W₂ cell holds iff its offset is not a hole).
-/

namespace RelaxedCollatz.Hole35Light

theorem mOf_ge_Bq (l : List Nat) (h : ∀ x ∈ l, 1 ≤ x) : Bq l.length ≤ mOf l := by
  induction l with
  | nil => simp [mOf, Bq]
  | cons a t ih =>
    have ha : 1 ≤ a := h a (by simp)
    have h2 : 2 ≤ 2 ^ a := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) ha
      simpa using this
    have iht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [mOf, Bq, List.length_cons]
    omega

/-- **Level bound.** A member below `B_(v+1)` has a representation with exactly `v` digits. -/
theorem truncate {c q v : Nat} (hA : InA c q) (hq : q < Bq (v + 1)) :
    ∃ l : List Nat, l.length = v ∧ l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, x ≤ c) ∧ mOf l = q := by
  obtain ⟨w, hw, hb, rfl, hlen⟩ := hA.pad v
  obtain ⟨l, m, rfl, hl⟩ : ∃ l m, w = l ++ m ∧ l.length = v :=
    ⟨w.take v, w.drop v, (List.take_append_drop v w).symm, by rw [List.length_take]; exact Nat.min_eq_left hlen⟩
  have hpw := List.pairwise_append.mp hw
  rw [mOf_append, hl] at hq
  have hm0 : mOf m = 0 := by
    rcases Nat.eq_zero_or_pos (mOf m) with h0 | h0
    · exact h0
    · exfalso
      obtain ⟨x, hx, hx1⟩ := mOf_pos_exists m h0
      have hall : ∀ y ∈ l, 1 ≤ y := fun y hy => Nat.le_trans hx1 (hpw.2.2 y hy x hx)
      have hge := mOf_ge_Bq l hall
      rw [hl] at hge
      have h3 := Nat.mul_le_mul_left (3 ^ v) h0
      have hB := two_Bq v
      simp only [Bq] at hq
      omega
  refine ⟨l, hl, hpw.1, fun x hx => hb x (List.mem_append_left m hx), ?_⟩
  rw [mOf_append, hm0]; simp

/-- A cell gives a member (no level bound needed). -/
theorem cell_inA {n v H q : Nat} (he : 3 ^ v * n + Bq v + q = 2 ^ H) (h : Steps n 1 v H) : InA H q := by
  obtain ⟨l, hl, hp, hb, hc⟩ := steps_staircase h
  refine ⟨l, hp, hb, ?_⟩
  have h1 := cOf_eq l
  rw [hl] at h1
  omega

/-- **Cells ⟷ membership.** -/
theorem cell_iff_inA {n v H q : Nat} (he : 3 ^ v * n + Bq v + q = 2 ^ H) (hq : q < Bq (v + 1)) :
    Steps n 1 v H ↔ InA H q := by
  constructor
  · exact cell_inA he
  · intro hA
    obtain ⟨l, hl, hp, hb, hm⟩ := truncate hA hq
    have h1 := cOf_eq l
    rw [hl] at h1
    have h := staircase_steps l hp n H 1 hb (by rw [hl]; omega)
    rw [hl] at h
    exact h

/-- A hole forbids the corresponding cell of every integer. -/
theorem no_cell_of_hole {n v H q : Nat} (hole : ∀ c, ¬ InA c q) (he : 3 ^ v * n + Bq v + q = 2 ^ H) :
    ¬ Steps n 1 v H := fun h => hole H (cell_inA he h)

/-- **W₂ cells in this language**: for `ρ = 2^a mod 3^k ≥ B_k`, the integer `⌊2^a/3^k⌋` reaches 1 with `k` triplings and
`a` halvings iff the offset `ρ − B_k` is in `A_a`. -/
theorem w2_cell_iff (k a : Nat) (hρ : Bq k ≤ 2 ^ a % 3 ^ k) :
    Steps (2 ^ a / 3 ^ k) 1 k a ↔ InA a (2 ^ a % 3 ^ k - Bq k) := by
  apply cell_iff_inA
  · have := Nat.div_add_mod (2 ^ a) (3 ^ k)
    omega
  · have h1 : 2 ^ a % 3 ^ k < 3 ^ k := Nat.mod_lt _ (three_pow_pos k)
    have hB := two_Bq k
    simp only [Bq]
    omega

/-- Controls: the hole `30` forbids the cell `(1, 6)` of `11` (`3·11 + 1 + 30 = 64`); and the cell `(1, 4)` of `5` is
the member `0` (`3·5 + 1 + 0 = 16`). -/
example : ¬ Steps 11 1 1 6 :=
  no_cell_of_hole (q := 30)
    (centre_block (L := 4) (v := 3) (r := 1) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)

example : Steps 5 1 1 4 :=
  (cell_iff_inA (q := 0) (by decide) (by decide)).mpr ⟨[], List.Pairwise.nil, (by intro x hx; cases hx), rfl⟩

#print axioms cell_iff_inA
#print axioms w2_cell_iff

end RelaxedCollatz.Hole35Light
