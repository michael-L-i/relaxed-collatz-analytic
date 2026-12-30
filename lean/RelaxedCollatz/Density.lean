import RelaxedCollatz.Tree

/-!
# A counting theorem

At least `((X / 5) ^ (3/10) - 1) / 3` of the numbers `1, …, X` are reachable.
The proof counts the nodes of the explicit tree of `Tree.lean` below `X`.
-/

namespace RelaxedCollatz

open Finset

/-- `κ ≤ r ^ (3/10)` follows from `κ ^ 10 ≤ r ^ 3`. -/
theorem le_rpow_three_tenths {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (h : κ ^ 10 ≤ r ^ 3) :
    κ ≤ r ^ ((3 : ℝ) / 10) := by
  have h1 : (κ ^ 10) ^ (((10 : ℕ) : ℝ)⁻¹) = κ := Real.pow_rpow_inv_natCast hκ (by norm_num)
  have h2 : (r ^ 3) ^ (((10 : ℕ) : ℝ)⁻¹) = r ^ ((3 : ℝ) / 10) := by
    rw [← Real.rpow_natCast r 3, ← Real.rpow_mul hr]
    norm_num
  calc κ = (κ ^ 10) ^ (((10 : ℕ) : ℝ)⁻¹) := h1.symm
    _ ≤ (r ^ 3) ^ (((10 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = r ^ ((3 : ℝ) / 10) := h2

/-- Size of a child in terms of the parent, after taking the power `3/10`. -/
theorem child_rpow {a c e E : ℕ} {X κ : ℝ} (ha : 0 < a) (hc : 0 < c) (hX : 0 ≤ X)
    (hle : 3 * c ≤ 2 ^ e * a) (heE : e ≤ E) (hκ0 : 0 ≤ κ)
    (hκ : κ ^ 10 ≤ ((3 : ℝ) / 2 ^ E) ^ 3) :
    κ * (X / a) ^ ((3 : ℝ) / 10) ≤ (X / c) ^ ((3 : ℝ) / 10) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hE : (0 : ℝ) < 2 ^ E := by positivity
  have hle' : (3 : ℝ) * c ≤ 2 ^ E * a := by
    have h1 : 2 ^ e * a ≤ 2 ^ E * a := Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by norm_num) heE)
    have h2 : 3 * c ≤ 2 ^ E * a := le_trans hle h1
    exact_mod_cast h2
  have hz : 0 ≤ X / a := div_nonneg hX haR.le
  have hr : (0 : ℝ) ≤ 3 / 2 ^ E := by positivity
  have hstep : 3 / 2 ^ E * (X / a) ≤ X / c := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hcR]
    nlinarith [mul_le_mul_of_nonneg_left hle' hX]
  calc κ * (X / a) ^ ((3 : ℝ) / 10)
      ≤ (3 / 2 ^ E) ^ ((3 : ℝ) / 10) * (X / a) ^ ((3 : ℝ) / 10) :=
        mul_le_mul_of_nonneg_right (le_rpow_three_tenths hκ0 hr hκ)
          (Real.rpow_nonneg hz _)
    _ = (3 / 2 ^ E * (X / a)) ^ ((3 : ℝ) / 10) := (Real.mul_rpow hr hz).symm
    _ ≤ (X / c) ^ ((3 : ℝ) / 10) :=
        Real.rpow_le_rpow (mul_nonneg hr hz) hstep (by norm_num)

theorem bound_nonpos {X a : ℕ} (ha : 0 < a) (h : X < a) :
    (((X : ℝ) / a) ^ ((3 : ℝ) / 10) - 1) / 3 ≤ 0 := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have h1 : (X : ℝ) / a ≤ 1 := by
    rw [div_le_one haR]; exact_mod_cast h.le
  have h2 : ((X : ℝ) / a) ^ ((3 : ℝ) / 10) ≤ 1 :=
    Real.rpow_le_one (by positivity) h1 (by norm_num)
  linarith

/-- Counting the tree below `X`. -/
theorem tree_count (X : ℕ) : ∀ m a : ℕ, X + 1 - a ≤ m → Good a →
    ∃ V : Finset ℕ, (∀ n ∈ V, n ≤ X ∧ ∃ w, n = walk a w) ∧
      (((X : ℝ) / a) ^ ((3 : ℝ) / 10) - 1) / 3 ≤ (V.card : ℝ) := by
  intro m
  induction m with
  | zero =>
    intro a hm ha
    refine ⟨∅, by simp, ?_⟩
    have := bound_nonpos (X := X) (a := a) (by have := ha.2.2; omega) (by omega)
    simpa using this
  | succ m ih =>
    intro a hm ha
    by_cases haX : X < a
    · refine ⟨∅, by simp, ?_⟩
      have := bound_nonpos (X := X) (a := a) (by have := ha.2.2; omega) haX
      simpa using this
    · have hapos : 0 < a := by have := ha.2.2; omega
      have hspec : ∀ ε : Fin 4, Good (child a (ex a ε)) ∧ a < child a (ex a ε) ∧
          3 * child a (ex a ε) ≤ 2 ^ ex a ε * a := by
        intro ε
        obtain ⟨h2, hm9⟩ := ex_spec ha.2.1 ε
        have hf := child_facts ha h2 hm9
        have he := child_eq hm9
        exact ⟨hf.1, hf.2, by omega⟩
      choose V hV using fun ε : Fin 4 =>
        ih (child a (ex a ε)) (by have := (hspec ε).2.1; omega) (hspec ε).1
      have hwalk : ∀ (ε : Fin 4) (v : List (Fin 4)),
          walk (child a (ex a ε)) v = walk a (v ++ [ε]) := by
        intro ε v; rw [walk_append]; rfl
      have hnot : a ∉ (univ : Finset (Fin 4)).biUnion V := by
        intro hmem
        obtain ⟨ε, _, hε⟩ := mem_biUnion.mp hmem
        obtain ⟨_, v, hv⟩ := (hV ε).1 a hε
        rw [hwalk] at hv
        have := walk_inj ha [] (v ++ [ε]) hv
        simp at this
      have hdisj : ∀ ε ∈ (univ : Finset (Fin 4)), ∀ ε' ∈ (univ : Finset (Fin 4)),
          ε ≠ ε' → Disjoint (V ε) (V ε') := by
        intro ε _ ε' _ hne
        rw [Finset.disjoint_left]
        intro n hn hn'
        obtain ⟨_, v, hv⟩ := (hV ε).1 n hn
        obtain ⟨_, v', hv'⟩ := (hV ε').1 n hn'
        rw [hwalk] at hv hv'
        have h := walk_inj ha _ _ (hv.symm.trans hv')
        have := (List.append_inj' h rfl).2
        simp at this
        exact hne this
      refine ⟨insert a ((univ : Finset (Fin 4)).biUnion V), ?_, ?_⟩
      · intro n hn
        rcases mem_insert.mp hn with rfl | hn
        · exact ⟨by omega, [], rfl⟩
        · obtain ⟨ε, _, hε⟩ := mem_biUnion.mp hn
          obtain ⟨hle, v, hv⟩ := (hV ε).1 n hε
          exact ⟨hle, v ++ [ε], by rw [hv, hwalk]⟩
      · rw [card_insert_of_notMem hnot, card_biUnion hdisj]
        push_cast
        rw [Fin.sum_univ_four]
        have hXR : (0 : ℝ) ≤ X := by positivity
        obtain ⟨e0, e1, e2, e3⟩ := ex_le ha.2.1
        have hcpos : ∀ ε : Fin 4, 0 < child a (ex a ε) := fun ε => by
          have := (hspec ε).2.1; omega
        have k0 := child_rpow (X := X) (κ := 0.49) hapos (hcpos 0) hXR (hspec 0).2.2 e0
          (by norm_num) (by norm_num)
        have k1 := child_rpow (X := X) (κ := 0.32) hapos (hcpos 1) hXR (hspec 1).2.2 e1
          (by norm_num) (by norm_num)
        have k2 := child_rpow (X := X) (κ := 0.14) hapos (hcpos 2) hXR (hspec 2).2.2 e2
          (by norm_num) (by norm_num)
        have k3 := child_rpow (X := X) (κ := 0.09) hapos (hcpos 3) hXR (hspec 3).2.2 e3
          (by norm_num) (by norm_num)
        have b0 := (hV 0).2
        have b1 := (hV 1).2
        have b2 := (hV 2).2
        have b3 := (hV 3).2
        have hz : (0 : ℝ) ≤ ((X : ℝ) / a) ^ ((3 : ℝ) / 10) :=
          Real.rpow_nonneg (by positivity) _
        linarith

open Classical in
/-- **Counting theorem.** At least `((X / 5) ^ (3/10) - 1) / 3` of the numbers
`0, …, X` are reachable. -/
theorem reach_count (X : ℕ) :
    (((X : ℝ) / 5) ^ ((3 : ℝ) / 10) - 1) / 3
      ≤ (((Finset.range (X + 1)).filter (fun n => Reach n)).card : ℝ) := by
  have h5 : Good 5 := ⟨by norm_num, by norm_num, le_refl 5⟩
  obtain ⟨V, hV, hcard⟩ := tree_count X (X + 1) 5 (by omega) h5
  have hsub : V ⊆ (Finset.range (X + 1)).filter (fun n => Reach n) := by
    intro n hn
    obtain ⟨hle, w, rfl⟩ := hV n hn
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), walk_reach h5 reach_five w⟩
  have hc : (V.card : ℝ) ≤ (((Finset.range (X + 1)).filter (fun n => Reach n)).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  have : ((5 : ℕ) : ℝ) = 5 := by norm_num
  rw [this] at hcard
  linarith

end RelaxedCollatz
