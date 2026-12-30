import RelaxedCollatz.PreimageTree

/-!
# Counting from a weight certificate

A weight function on residues modulo `M` that satisfies the Krasikov-type
inequality `hC` at every node yields a lower bound `c * X ^ γ` for the number
of reachable integers up to `X`.  The node inequality is checked separately
(by a finite computation) for each concrete certificate.
-/

namespace RelaxedCollatz

open Finset

/-- The valid exponents `1 ≤ i ≤ L` at the node `a`. -/
def exps (L a : ℕ) : Finset ℕ := (Finset.Icc 1 L).filter (fun i => Valid a i)

open Classical in
/-- Tree nodes below the word `u` that are at most `X`. -/
noncomputable def desc (X : ℕ) (u : List ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter
    (fun n => ∃ v : List ℕ, ValidW 5 (v ++ u) ∧ n = walkE 5 (v ++ u))

theorem mem_desc {X : ℕ} {u : List ℕ} {n : ℕ} :
    n ∈ desc X u ↔ n ≤ X ∧ ∃ v : List ℕ, ValidW 5 (v ++ u) ∧ n = walkE 5 (v ++ u) := by
  classical
  unfold desc
  rw [mem_filter, mem_range]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

/-- The node itself and the subtrees of its children are disjoint parts of its subtree. -/
theorem desc_card (L X : ℕ) (u : List ℕ) (hu : ValidW 5 u) (hX : walkE 5 u ≤ X) :
    1 + ∑ i ∈ exps L (walkE 5 u), (desc X (i :: u)).card ≤ (desc X u).card := by
  have happ : ∀ (v : List ℕ) (i : ℕ), (v ++ [i]) ++ u = v ++ i :: u := by
    intro v i; simp
  have hnot : walkE 5 u ∉ (exps L (walkE 5 u)).biUnion (fun i => desc X (i :: u)) := by
    intro hmem
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hmem
    obtain ⟨_, v, hv, he⟩ := mem_desc.mp hi
    have h := walkE_inj _ _ hu hv he
    have := congrArg List.length h
    simp at this
    omega
  have hdisj : ∀ i ∈ exps L (walkE 5 u), ∀ j ∈ exps L (walkE 5 u), i ≠ j →
      Disjoint (desc X (i :: u)) (desc X (j :: u)) := by
    intro i _ j _ hne
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨_, v, hv, he⟩ := mem_desc.mp hn
    obtain ⟨_, v', hv', he'⟩ := mem_desc.mp hn'
    have h := walkE_inj _ _ hv hv' (he.symm.trans he')
    rw [← happ v i, ← happ v' j] at h
    have h3 := List.append_cancel_right h
    have := (List.append_inj' h3 rfl).2
    simp at this
    exact hne this
  have hsub : insert (walkE 5 u) ((exps L (walkE 5 u)).biUnion (fun i => desc X (i :: u)))
      ⊆ desc X u := by
    intro n hn
    rcases mem_insert.mp hn with rfl | hn
    · exact mem_desc.mpr ⟨hX, [], hu, rfl⟩
    · obtain ⟨i, _, hi⟩ := mem_biUnion.mp hn
      obtain ⟨hle, v, hv, he⟩ := mem_desc.mp hi
      exact mem_desc.mpr ⟨hle, v ++ [i], by rw [happ]; exact hv, by rw [happ]; exact he⟩
  have := card_le_card hsub
  rw [card_insert_of_notMem hnot, card_biUnion hdisj] at this
  omega

/-- Size of a child after taking the power `γ`. -/
theorem child_rpow_gen {a c i : ℕ} {X κ γ : ℝ} (ha : 0 < a) (hc : 0 < c) (hX : 0 ≤ X)
    (hγ : 0 ≤ γ) (hle : 3 * c ≤ 2 ^ i * a) (hκ : κ ≤ ((3 : ℝ) / 2 ^ i) ^ γ) :
    κ * (X / a) ^ γ ≤ (X / c) ^ γ := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hle' : (3 : ℝ) * c ≤ 2 ^ i * a := by exact_mod_cast hle
  have hz : 0 ≤ X / a := div_nonneg hX haR.le
  have hr : (0 : ℝ) ≤ 3 / 2 ^ i := by positivity
  have hstep : 3 / 2 ^ i * (X / a) ≤ X / c := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hcR]
    nlinarith [mul_le_mul_of_nonneg_left hle' hX]
  calc κ * (X / a) ^ γ
      ≤ (3 / 2 ^ i) ^ γ * (X / a) ^ γ :=
        mul_le_mul_of_nonneg_right hκ (Real.rpow_nonneg hz _)
    _ = (3 / 2 ^ i * (X / a)) ^ γ := (Real.mul_rpow hr hz).symm
    _ ≤ (X / c) ^ γ := Real.rpow_le_rpow (mul_nonneg hr hz) hstep hγ

/-- The potential of a node. -/
noncomputable def pot (L M : ℕ) (γ : ℝ) (w : ℕ → ℝ) (X a : ℕ) : ℝ :=
  w (a % M) * ((X : ℝ) / a) ^ γ - 1 / L

section main

variable {L M : ℕ} {γ : ℝ} {w κ : ℕ → ℝ}

theorem pot_far (hL : 0 < L) (hγ : 0 ≤ γ) (hw : ∀ m, 0 ≤ w m ∧ w m ≤ 1 / L)
    {X a : ℕ} (ha : 0 < a) (h : X < a) : pot L M γ w X a ≤ 0 := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have h1 : (X : ℝ) / a ≤ 1 := by rw [div_le_one haR]; exact_mod_cast h.le
  have h2 : ((X : ℝ) / a) ^ γ ≤ 1 := Real.rpow_le_one (by positivity) h1 hγ
  have h3 : 0 ≤ ((X : ℝ) / a) ^ γ := Real.rpow_nonneg (by positivity) _
  obtain ⟨hw0, hw1⟩ := hw (a % M)
  unfold pot
  nlinarith

theorem pot_step (hL : 0 < L) (hγ : 0 ≤ γ)
    (hκ : ∀ i, 1 ≤ i → i ≤ L → 0 ≤ κ i ∧ κ i ≤ ((3 : ℝ) / 2 ^ i) ^ γ)
    (hw : ∀ m, 0 ≤ w m ∧ w m ≤ 1 / L)
    (hC : ∀ a, Node a → w (a % M) ≤ ∑ i ∈ exps L a, κ i * w (child a i % M))
    (X : ℕ) (u : List ℕ) (hu : ValidW 5 u)
    (hbad : ((desc X u).card : ℝ) < pot L M γ w X (walkE 5 u)) :
    walkE 5 u ≤ X ∧ ∃ i, ValidW 5 (i :: u) ∧
      ((desc X (i :: u)).card : ℝ) < pot L M γ w X (walkE 5 (i :: u)) := by
  have hapos : 0 < walkE 5 u := walkE_pos (by norm_num) u hu
  have haX : walkE 5 u ≤ X := by
    by_contra hgt
    have := pot_far (M := M) hL hγ hw hapos (not_le.mp hgt)
    have hc : (0 : ℝ) ≤ ((desc X u).card : ℝ) := by positivity
    linarith
  refine ⟨haX, ?_⟩
  by_contra hno
  have hall : ∀ i ∈ exps L (walkE 5 u),
      pot L M γ w X (child (walkE 5 u) i) ≤ ((desc X (i :: u)).card : ℝ) := by
    intro i hi
    by_contra hlt
    exact hno ⟨i, ⟨(mem_filter.mp hi).2, hu⟩, not_le.mp hlt⟩
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hXR : (0 : ℝ) ≤ X := by positivity
  have hz : (0 : ℝ) ≤ ((X : ℝ) / walkE 5 u) ^ γ := Real.rpow_nonneg (by positivity) _
  -- each child: its potential plus `1/L` dominates `κ w z^γ`
  have hchild : ∀ i ∈ exps L (walkE 5 u),
      κ i * w (child (walkE 5 u) i % M) * ((X : ℝ) / walkE 5 u) ^ γ
        ≤ ((desc X (i :: u)).card : ℝ) + 1 / L := by
    intro i hi
    obtain ⟨hI, hv⟩ := mem_filter.mp hi
    obtain ⟨h1, hLi⟩ := mem_Icc.mp hI
    obtain ⟨hκ0, hκ1⟩ := hκ i h1 hLi
    have he := child_eq hv.2
    have hcpos := (child_node hv).2
    have hr := child_rpow_gen (X := (X : ℝ)) hapos hcpos hXR hγ (by omega) hκ1
    have hwc := (hw (child (walkE 5 u) i % M)).1
    have hp := hall i hi
    unfold pot at hp
    nlinarith [mul_le_mul_of_nonneg_left hr hwc]
  have hcard : ((exps L (walkE 5 u)).card : ℝ) ≤ L := by
    have h1 : (exps L (walkE 5 u)).card ≤ (Finset.Icc 1 L).card := card_filter_le _ _
    rw [Nat.card_Icc] at h1
    have h2 : (exps L (walkE 5 u)).card ≤ L := by omega
    exact_mod_cast h2
  have hsum : w (walkE 5 u % M) * ((X : ℝ) / walkE 5 u) ^ γ
      ≤ ∑ i ∈ exps L (walkE 5 u), (((desc X (i :: u)).card : ℝ) + 1 / L) := by
    calc w (walkE 5 u % M) * ((X : ℝ) / walkE 5 u) ^ γ
        ≤ (∑ i ∈ exps L (walkE 5 u), κ i * w (child (walkE 5 u) i % M))
            * ((X : ℝ) / walkE 5 u) ^ γ :=
          mul_le_mul_of_nonneg_right (hC _ (walkE_node node_five u hu)) hz
      _ = ∑ i ∈ exps L (walkE 5 u),
            κ i * w (child (walkE 5 u) i % M) * ((X : ℝ) / walkE 5 u) ^ γ := sum_mul _ _ _
      _ ≤ _ := sum_le_sum hchild
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hsum
  have hfrac : ((exps L (walkE 5 u)).card : ℝ) * (1 / L) ≤ 1 := by
    rw [mul_one_div, div_le_one hLR]; exact hcard
  have hdc := desc_card L X u hu haX
  have hdcR : (1 : ℝ) + ∑ i ∈ exps L (walkE 5 u), ((desc X (i :: u)).card : ℝ)
      ≤ ((desc X u).card : ℝ) := by exact_mod_cast hdc
  unfold pot at hbad
  have hLinv : (0 : ℝ) < 1 / L := by positivity
  linarith

theorem pot_path (hL : 0 < L) (hγ : 0 ≤ γ)
    (hκ : ∀ i, 1 ≤ i → i ≤ L → 0 ≤ κ i ∧ κ i ≤ ((3 : ℝ) / 2 ^ i) ^ γ)
    (hw : ∀ m, 0 ≤ w m ∧ w m ≤ 1 / L)
    (hC : ∀ a, Node a → w (a % M) ≤ ∑ i ∈ exps L a, κ i * w (child a i % M))
    (X : ℕ) (hbad : ((desc X []).card : ℝ) < pot L M γ w X 5) :
    ∀ d : ℕ, ∃ u : List ℕ, ValidW 5 u ∧
      ((desc X u).card : ℝ) < pot L M γ w X (walkE 5 u) ∧ u.length = d ∧
      ∃ S : Finset ℕ, S ⊆ Finset.range (X + 1) ∧ S.card = d ∧
        ∀ n ∈ S, ∃ v : List ℕ, ValidW 5 v ∧ v.length < d ∧ n = walkE 5 v := by
  intro d
  induction d with
  | zero => exact ⟨[], trivial, hbad, rfl, ∅, by simp, rfl, by simp⟩
  | succ d ih =>
    obtain ⟨u, hu, hb, hlen, S, hS, hcard, hmem⟩ := ih
    obtain ⟨haX, i, hvi, hbi⟩ := pot_step hL hγ hκ hw hC X u hu hb
    have hnot : walkE 5 u ∉ S := by
      intro hin
      obtain ⟨v, hv, hvl, he⟩ := hmem _ hin
      have := walkE_inj _ _ hu hv he
      rw [this] at hlen
      omega
    refine ⟨i :: u, hvi, hbi, by simp [hlen], insert (walkE 5 u) S, ?_, ?_, ?_⟩
    · intro n hn
      rcases mem_insert.mp hn with rfl | hn
      · exact mem_range.mpr (by omega)
      · exact hS hn
    · rw [card_insert_of_notMem hnot, hcard]
    · intro n hn
      rcases mem_insert.mp hn with rfl | hn
      · exact ⟨u, hu, by omega, rfl⟩
      · obtain ⟨v, hv, hvl, he⟩ := hmem n hn
        exact ⟨v, hv, by omega, he⟩

open Classical in
/-- **Counting from a certificate.** -/
theorem count_of_certificate (hL : 0 < L) (hγ : 0 ≤ γ)
    (hκ : ∀ i, 1 ≤ i → i ≤ L → 0 ≤ κ i ∧ κ i ≤ ((3 : ℝ) / 2 ^ i) ^ γ)
    (hw : ∀ m, 0 ≤ w m ∧ w m ≤ 1 / L)
    (hC : ∀ a, Node a → w (a % M) ≤ ∑ i ∈ exps L a, κ i * w (child a i % M))
    (P : ℕ → Prop) (hP : ∀ v : List ℕ, ValidW 5 v → P (walkE 5 v)) (X : ℕ) :
    w (5 % M) * ((X : ℝ) / 5) ^ γ - 1 / L
      ≤ (((Finset.range (X + 1)).filter (fun n => P n)).card : ℝ) := by
  have hmain : pot L M γ w X 5 ≤ ((desc X []).card : ℝ) := by
    by_contra hlt
    obtain ⟨u, _, _, _, S, hS, hcard, _⟩ :=
      pot_path hL hγ hκ hw hC X (not_le.mp hlt) (X + 2)
    have := card_le_card hS
    rw [card_range, hcard] at this
    omega
  have hsub : desc X [] ⊆ (Finset.range (X + 1)).filter (fun n => P n) := by
    intro n hn
    obtain ⟨hle, v, hv, rfl⟩ := mem_desc.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hP _ hv⟩
  have hc : ((desc X []).card : ℝ)
      ≤ (((Finset.range (X + 1)).filter (fun n => P n)).card : ℝ) := by
    exact_mod_cast card_le_card hsub
  unfold pot at hmain
  have h5 : ((5 : ℕ) : ℝ) = 5 := by norm_num
  rw [h5] at hmain
  linarith

end main

end RelaxedCollatz
