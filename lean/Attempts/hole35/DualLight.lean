import Attempts.hole35.CovLight

/-!
# Track `hole35`, scoped attack round 46 (A573): the dual (column) form of the stable set

Rows: `q = Σ_i 3^i (2^(l_i) − 1)`, `l` non-increasing (`mOf`).  Columns: `q = Σ_j 2^j B_(h_j)`, `h` non-increasing (`dOf`),
`B_k = (3^k − 1)/2`.  Both describe sums of `2^j 3^i` over a Young diagram (A301); here the equality of the two sets is
proved without conjugating partitions, through a column recursion for the row form.

* `RA n q`   : `q` has a row representation with at most `n` rows.
* `RA_col`   : `RA n q ⟺ q = 0 ∨ ∃ k q', 1 ≤ k ≤ n ∧ RA k q' ∧ q = B_k + 2 q'`  (remove the first column).
* `DA n q`   : `q` has a column representation with all heights `≤ n`.
* `RA_iff_DA`, `stable_iff_dual : (∃ c, InA c q) ⟺ ∃ h, h non-increasing ∧ dOf h = q`.
-/

namespace RelaxedCollatz.Hole35Light

/-- Column sum `Σ_j 2^j B_(h_j)`. -/
def dOf : List ℕ → ℕ
  | [] => 0
  | k :: t => Bq k + 2 * dOf t

def RA (n q : ℕ) : Prop := ∃ l : List ℕ, l.length ≤ n ∧ l.Pairwise (· ≥ ·) ∧ mOf l = q

def DA (n q : ℕ) : Prop := ∃ h : List ℕ, h.Pairwise (· ≥ ·) ∧ (∀ x ∈ h, x ≤ n) ∧ dOf h = q

theorem mOf_map_succ (l : List ℕ) : mOf (l.map (· + 1)) = Bq l.length + 2 * mOf l := by
  induction l with
  | nil => simp [mOf, Bq]
  | cons h t ih =>
    have h1 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    simp only [List.map_cons, mOf, ih, List.length_cons, Bq, Nat.pow_succ]
    omega

theorem mOf_all_zero (l : List ℕ) (h : ∀ x ∈ l, x = 0) : mOf l = 0 := by
  rcases Nat.eq_zero_or_pos (mOf l) with h0 | h0
  · exact h0
  · obtain ⟨x, hx, hx1⟩ := mOf_pos_exists l h0
    have := h x hx
    omega

theorem dOf_all_zero (h : List ℕ) (hz : ∀ x ∈ h, x = 0) : dOf h = 0 := by
  induction h with
  | nil => rfl
  | cons k t ih =>
    have hk := hz k (by simp)
    have ht := ih (fun x hx => hz x (List.mem_cons_of_mem _ hx))
    simp only [dOf]
    rw [hk, ht]
    rfl

/-- Dropping the zero rows. -/
theorem drop_zeros : ∀ (l : List ℕ), l.Pairwise (· ≥ ·) →
    ∃ p : List ℕ, p.Sublist l ∧ (∀ x ∈ p, 1 ≤ x) ∧ mOf p = mOf l := by
  intro l
  induction l with
  | nil => intro _; exact ⟨[], List.Sublist.refl _, (by intro x hx; cases hx), rfl⟩
  | cons h t ih =>
    intro hp
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · refine ⟨[], List.nil_sublist _, (by intro x hx; cases hx), ?_⟩
      have ht : mOf t = 0 := mOf_all_zero t (fun x hx => by
        have := List.rel_of_pairwise_cons hp hx
        omega)
      simp only [mOf]
      rw [ht, h0]
      rfl
    · obtain ⟨p, hsub, hpos, hm⟩ := ih hp.of_cons
      refine ⟨h :: p, hsub.cons₂ h, ?_, by simp only [mOf, hm]⟩
      intro x hx
      rcases List.mem_cons.mp hx with e | e
      · rw [e]; exact h0
      · exact hpos x e

/-- **Column recursion** for the row form. -/
theorem RA_col (n q : ℕ) : RA n q ↔ q = 0 ∨ ∃ k q', 1 ≤ k ∧ k ≤ n ∧ RA k q' ∧ q = Bq k + 2 * q' := by
  constructor
  · rintro ⟨l, hlen, hp, rfl⟩
    obtain ⟨p, hsub, hpos, hm⟩ := drop_zeros l hp
    rcases Nat.eq_zero_or_pos (mOf l) with h0 | h0
    · left; exact h0
    · right
      have hpp : p.Pairwise (· ≥ ·) := hp.sublist hsub
      have hpl : p.length ≤ l.length := hsub.length_le
      have hmap : (p.map (· - 1)).map (· + 1) = p := by
        rw [List.map_map]
        have : ∀ x ∈ p, ((· + 1) ∘ (· - 1)) x = x := by
          intro x hx
          have := hpos x hx
          simp only [Function.comp]
          omega
        rw [List.map_congr_left this, List.map_id']
      have he : mOf p = Bq p.length + 2 * mOf (p.map (· - 1)) := by
        have h1 := mOf_map_succ (p.map (· - 1))
        rw [hmap, List.length_map] at h1
        exact h1
      have hk1 : 1 ≤ p.length := by
        rcases Nat.eq_zero_or_pos p.length with hz | hz
        · have hnil : p = [] := List.eq_nil_of_length_eq_zero hz
          rw [hnil] at hm
          simp only [mOf] at hm
          omega
        · exact hz
      exact ⟨p.length, mOf (p.map (· - 1)), hk1, by omega,
        ⟨p.map (· - 1), by simp, hpp.map _ (fun a b hab => Nat.sub_le_sub_right hab 1), rfl⟩, by rw [← hm, he]⟩
  · rintro (rfl | ⟨k, q', hk1, hkn, ⟨l, hlen, hp, rfl⟩, rfl⟩)
    · exact ⟨[], Nat.zero_le _, List.Pairwise.nil, rfl⟩
    · have hL : (l ++ List.replicate (k - l.length) 0).length = k := by simp; omega
      have hpad : (l ++ List.replicate (k - l.length) 0).Pairwise (· ≥ ·) := by
        rw [List.pairwise_append]
        refine ⟨hp, by simp [List.pairwise_replicate], fun a _ b hb => ?_⟩
        have := List.eq_of_mem_replicate hb
        omega
      have hmapP : ((l ++ List.replicate (k - l.length) 0).map (· + 1)).Pairwise (· ≥ ·) :=
        hpad.map _ (fun a b hab => Nat.add_le_add_right hab 1)
      refine ⟨(l ++ List.replicate (k - l.length) 0).map (· + 1), by rw [List.length_map, hL]; exact hkn,
        hmapP, ?_⟩
      rw [mOf_map_succ, hL, mOf_append, mOf_replicate_zero]
      simp

theorem RA_to_DA : ∀ (q n : ℕ), RA n q → DA n q := by
  intro q
  induction q using Nat.strongRecOn with
  | _ q ih =>
    intro n h
    rcases (RA_col n q).mp h with h0 | ⟨k, q', hk1, hkn, hq', he⟩
    · exact ⟨[], List.Pairwise.nil, (by intro x hx; cases hx), by rw [h0]; rfl⟩
    · have hBk : 1 ≤ Bq k := Nat.le_trans hk1 (le_Bq k)
      obtain ⟨h', hp', hb', hd'⟩ := ih q' (by omega) k hq'
      exact ⟨k :: h', List.pairwise_cons.mpr ⟨fun a ha => hb' a ha, hp'⟩, (fun x hx => by
        rcases List.mem_cons.mp hx with e | e
        · omega
        · exact Nat.le_trans (hb' x e) hkn), by simp only [dOf]; rw [hd', he]⟩

theorem DA_to_RA : ∀ (h : List ℕ), h.Pairwise (· ≥ ·) → ∀ n, (∀ x ∈ h, x ≤ n) → RA n (dOf h) := by
  intro h
  induction h with
  | nil => intro _ n _; exact ⟨[], Nat.zero_le _, List.Pairwise.nil, rfl⟩
  | cons k t ih =>
    intro hp n hb
    have hbt : ∀ x ∈ t, x ≤ k := fun x hx => List.rel_of_pairwise_cons hp hx
    have ht := ih hp.of_cons k hbt
    rcases Nat.eq_zero_or_pos k with hk | hk
    · have hz : dOf t = 0 := dOf_all_zero t (fun x hx => by have := hbt x hx; omega)
      have e : dOf (k :: t) = 0 := by simp only [dOf]; rw [hz, hk]; rfl
      rw [e]
      exact ⟨[], Nat.zero_le _, List.Pairwise.nil, rfl⟩
    · exact (RA_col n _).mpr (Or.inr ⟨k, dOf t, hk, hb k (by simp), ht, rfl⟩)

/-- Rows `≤ n` ⟺ column heights `≤ n`. -/
theorem RA_iff_DA (n q : ℕ) : RA n q ↔ DA n q := by
  constructor
  · exact RA_to_DA q n
  · rintro ⟨h, hp, hb, rfl⟩
    exact DA_to_RA h hp n hb

/-- **The stable set in column form**: `q` is in some `A_c` iff `q = Σ_j 2^j B_(h_j)` with `h` non-increasing. -/
theorem stable_iff_dual (q : ℕ) : (∃ c, InA c q) ↔ ∃ h : List ℕ, h.Pairwise (· ≥ ·) ∧ dOf h = q := by
  constructor
  · rintro ⟨c, l, hp, _, rfl⟩
    obtain ⟨h, hp', _, hd⟩ := RA_to_DA (mOf l) l.length ⟨l, Nat.le_refl _, hp, rfl⟩
    exact ⟨h, hp', hd⟩
  · rintro ⟨h, hp, rfl⟩
    have hRA : ∃ n, RA n (dOf h) := by
      cases h with
      | nil => exact ⟨0, [], Nat.zero_le _, List.Pairwise.nil, rfl⟩
      | cons k t =>
        refine ⟨k, DA_to_RA (k :: t) hp k (fun x hx => ?_)⟩
        rcases List.mem_cons.mp hx with e | e
        · omega
        · exact List.rel_of_pairwise_cons hp e
    obtain ⟨n, l, _, hpl, hm⟩ := hRA
    refine ⟨dOf h, l, hpl, fun x hx => ?_, hm⟩
    have h2 := top_le l hpl x hx
    have h3 : x < 2 ^ x := Nat.lt_two_pow_self
    omega

/-- Controls: `6 = B_2 + 2 B_1` (columns `[2, 1]`) is `mOf [2, 1] = 3 + 3`; and the hole `9` has no column form. -/
example : dOf [2, 1] = mOf [2, 1] := by decide
example : ¬ ∃ h : List ℕ, h.Pairwise (· ≥ ·) ∧ dOf h = 9 := by
  intro hh
  obtain ⟨c, hc⟩ := (stable_iff_dual 9).mpr hh
  exact not_inA_of_memA (f := 9) (c := 4) (by decide) (by decide) (inA_of_le_two_pow hc (by decide))

#print axioms RA_col
#print axioms stable_iff_dual

end RelaxedCollatz.Hole35Light
