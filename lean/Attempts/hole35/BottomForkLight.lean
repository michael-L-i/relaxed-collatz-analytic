import Attempts.hole35.W2Light

/-!
For a tight staircase below (3^k-2), the bottom row is zero and the
row above it is at most one. In the class-five case
(8 \mid D-3^{k-1}), the bottom triple is exactly [0,0,0] or [1,1,0].
This classifies witnesses, without assuming they can be repaired.
-/

namespace RelaxedCollatz.Hole35Light

theorem bottom_fork {w : List Nat} {c b a : Nat}
    (hs : (w ++ [c,b,a]).Pairwise (· ≥ ·))
    (hsize : cOf (w ++ [c,b,a]) + 2 < 3 ^ (w.length + 3))
    (h8 : 8 ∣ cOf (w ++ [c,b])) :
    a = 0 ∧ ((b = 0 ∧ c = 0) ∨ (b = 1 ∧ c = 1)) := by
  have hall (e : Nat) (he : e ∈ w ++ [c,b,a]) : a ≤ e := by
    have h := (List.pairwise_append.mp hs).2.2
    rcases List.mem_append.mp he with hw | ht
    · exact h e hw a (by simp)
    · have ht' : e = c ∨ e = b ∨ e = a := by simpa using ht
      have hh := (List.pairwise_append.mp hs).2.1
      simp at hh
      rcases ht' with rfl | rfl | rfl <;> omega
  have ha : a = 0 := by
    by_contra h
    have hge := cOf_ge (w ++ [c,b,a]) 1 (fun e he => by have := hall e he; omega)
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
      Nat.reduceAdd, Nat.reducePow] at hge
    have hB := two_Bq (w.length + 3)
    omega
  have hcb : b ≤ c := by
    have hh := (List.pairwise_append.mp hs).2.1
    simp at hh
    omega
  have hhead (e : Nat) (he : e ∈ w ++ [c]) : c ≤ e := by
    rcases List.mem_append.mp he with hw | ht
    · exact (List.pairwise_append.mp hs).2.2 e hw c (by simp)
    · have : e = c := by simpa using ht
      omega
  have hb : b ≤ 1 := by
    by_contra h
    have hge := cOf_ge (w ++ [c,b]) 2 (by
      intro e he
      rcases List.mem_append.mp he with hw | ht
      · have := hhead e (List.mem_append_left _ hw)
        omega
      · have : e = c ∨ e = b := by simpa using ht
        omega)
    have hD : cOf (w ++ [c,b,a]) = cOf (w ++ [c,b]) + 3 ^ (w.length + 2) := by
      rw [show w ++ [c,b,a] = (w ++ [c,b]) ++ [a] by simp]
      rw [cOf_append, ha]
      simp [cOf]
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
      Nat.reduceAdd, Nat.reducePow] at hge
    have hB := two_Bq (w.length + 2)
    have hp : 3 ^ (w.length + 3) = 3 ^ (w.length + 2) * 3 := by rw [show w.length + 3 = w.length + 2 + 1 by omega, pow_succ]
    omega
  refine ⟨ha, ?_⟩
  have hE : cOf (w ++ [c,b]) = cOf (w ++ [c]) + 3 ^ (w.length + 1) * 2 ^ b := by
    rw [show w ++ [c,b] = (w ++ [c]) ++ [b] by simp, cOf_append]
    simp [cOf]
  have hodd : 3 ^ (w.length + 1) % 2 = 1 := by
    have aux (n : Nat) : 3 ^ n % 2 = 1 := by
      induction n with
      | zero => decide
      | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
    exact aux _
  rcases (show b = 0 ∨ b = 1 by omega) with h0 | h1
  · left
    refine ⟨h0, ?_⟩
    by_contra h
    have hb2 := cOf_even (w ++ [c]) (fun e he => by have := hhead e he; omega)
    have hdiv : 2 ∣ cOf (w ++ [c,b]) := dvd_trans (by decide : 2 ∣ 8) h8
    have hmod := Nat.mod_eq_zero_of_dvd hdiv
    rw [hE, h0] at hmod
    simp only [pow_zero, Nat.mul_one] at hmod
    omega
  · right
    refine ⟨h1, ?_⟩
    by_contra h
    have hc4 : 4 ∣ cOf (w ++ [c]) :=
      cOf_dvd (w ++ [c]) 2 (fun e he => by have := hhead e he; omega)
    have hdiv : 4 ∣ cOf (w ++ [c,b]) := dvd_trans (by decide : 4 ∣ 8) h8
    have hmod := Nat.mod_eq_zero_of_dvd hdiv
    have hcmod := Nat.mod_eq_zero_of_dvd hc4
    rw [hE, h1] at hmod
    norm_num at hmod
    omega

/-- On class five the divisibility condition arises directly from the cell equation. -/
theorem bottom_fork_of_cell {w : List Nat} {c b e a N : Nat}
    (hs : (w ++ [c,b,e]).Pairwise (· ≥ ·))
    (hsize : cOf (w ++ [c,b,e]) + 2 < 3 ^ (w.length + 3))
    (ha : 3 ≤ a) (hN : N % 8 = 5)
    (heq : cOf (w ++ [c,b,e]) + 3 ^ (w.length + 3) * N = 2 ^ a) :
    e = 0 ∧ ((b = 0 ∧ c = 0) ∨ (b = 1 ∧ c = 1)) := by
  have he : e = 0 := by
    by_contra hn
    have hge := cOf_ge (w ++ [c,b,e]) 1 (by
      intro x hx
      rcases List.mem_append.mp hx with hw | ht
      · have := (List.pairwise_append.mp hs).2.2 x hw e (by simp)
        omega
      · have hmem : x = c ∨ x = b ∨ x = e := by simpa using ht
        have htail := (List.pairwise_append.mp hs).2.1
        simp at htail
        rcases hmem with rfl | rfl | rfl <;> omega)
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
      Nat.reduceAdd, Nat.reducePow] at hge
    have := two_Bq (w.length + 3)
    omega
  have hv : cOf (w ++ [c,b,e]) = cOf (w ++ [c,b]) + 3 ^ (w.length + 2) := by
    rw [show w ++ [c,b,e] = (w ++ [c,b]) ++ [e] by simp, cOf_append, he]
    simp [cOf]
  have hn8 : 8 ∣ 3 * N + 1 := by omega
  have hterm : 8 ∣ 3 ^ (w.length + 2) * (3 * N + 1) := Nat.dvd_trans hn8 (Nat.dvd_mul_left _ _)
  have hpow : 8 ∣ 2 ^ a := Nat.pow_dvd_pow 2 ha
  have hsplit : cOf (w ++ [c,b]) + 3 ^ (w.length + 2) * (3 * N + 1) = 2 ^ a := by
    rw [hv, show 3 ^ (w.length + 3) = 3 ^ (w.length + 2) * 3 by
      rw [show w.length + 3 = (w.length + 2) + 1 by omega, pow_succ]] at heq
    calc
      _ = cOf (w ++ [c,b]) + 3 ^ (w.length + 2) + 3 ^ (w.length + 2) * 3 * N := by ring
      _ = _ := heq
  rw [← hsplit] at hpow
  exact bottom_fork hs hsize ((Nat.dvd_add_iff_left hterm).mpr hpow)

/-- A contracting dyadic scale for a tight-to-tight splice with a gap
of at least three forces the retained ternary level below the removed one.
Here A = 3^m, P = 3^(k-m) and B = 2^s. -/
theorem long_contraction {A B P : Nat} (hA : 3 ≤ A) (hP : 1 ≤ P)
    (hB : A + 3 ≤ B) (hwindow : B * (P - 1) < (A + 1) * P) : P < A := by
  by_contra hn
  have hAP : A ≤ P := by omega
  have hb := Nat.mul_le_mul_right (P - 1) hB
  have hpos : 1 ≤ P := hP
  have hp' : P - 1 + 1 = P := by omega
  have hbig : (A + 1) * P ≤ (A + 3) * (P - 1) := by
    have he : (A + 3) * (P - 1) + (A + 3) = (A + 1) * P + 2 * P := by
      calc
        _ = (A + 3) * (P - 1 + 1) := by ring
        _ = _ := by rw [hp']; ring
    omega
  omega

private theorem split_last_three {l : List Nat} (h : 3 ≤ l.length) :
    ∃ w c b e, l = w ++ [c,b,e] := by
  cases hr : l.reverse with
  | nil =>
    have hh : l.length = 0 := by
      simpa only [List.length_reverse, List.length_nil] using congrArg List.length hr
    omega
  | cons e tl =>
    cases tl with
    | nil =>
      have hh : l.length = 1 := by
        simpa only [List.length_reverse, List.length_nil, List.length_cons] using congrArg List.length hr
      omega
    | cons b tl =>
      cases tl with
      | nil =>
        have hh : l.length = 2 := by
          simpa only [List.length_reverse, List.length_nil, List.length_cons] using congrArg List.length hr
        omega
      | cons c tl =>
        refine ⟨tl.reverse,c,b,e,?_⟩
        have hh := congrArg List.reverse hr
        simpa using hh

/-- Exact class-five fork, not just a restriction on constructed examples.
The second branch keeps the common power of two in its prefix. -/
theorem class_five_fork_iff {m D a N : Nat}
    (hsize : D + 2 < 3 ^ (m+3)) (ha : 3 ≤ a) (hN : N % 8 = 5)
    (heq : D + 3 ^ (m+3) * N = 2 ^ a) :
    InFL (m+3) D ↔
      (∃ d, InFL m d ∧ D = d + 13 * 3 ^ m) ∨
      (∃ w : List Nat, w.length = m ∧ w.Pairwise (· ≥ ·) ∧
         (∀ x ∈ w, 1 ≤ x) ∧ D = cOf w + 17 * 3 ^ m) := by
  constructor
  · rintro ⟨l,hlen,hs,hD⟩
    obtain ⟨w,c,b,e,rfl⟩ := split_last_three (by omega : 3 ≤ l.length)
    have hw : w.length = m := by simp at hlen; omega
    have hs' : cOf (w ++ [c,b,e]) + 2 < 3 ^ (w.length+3) := by rwa [hD,hw]
    have heq' : cOf (w ++ [c,b,e]) + 3 ^ (w.length+3)*N = 2^a := by rwa [hD,hw]
    obtain ⟨rfl,h | h⟩ := bottom_fork_of_cell hs hs' ha hN heq'
    · obtain ⟨rfl,rfl⟩ := h
      refine Or.inl ⟨cOf w, ⟨w,hw,(List.pairwise_append.mp hs).1,rfl⟩, ?_⟩
      rw [←hD,cOf_append,hw]
      norm_num [cOf]
      ring
    · obtain ⟨rfl,rfl⟩ := h
      refine Or.inr ⟨w,hw,(List.pairwise_append.mp hs).1,?_,?_⟩
      · intro x hx
        exact (List.pairwise_append.mp hs).2.2 x hx 1 (by simp)
      · rw [←hD,cOf_append,hw]
        norm_num [cOf]
        ring
  · rintro (⟨d,⟨w,hw,hs,hd⟩,he⟩ | ⟨w,hw,hs,h1,he⟩)
    · refine ⟨w ++ [0,0,0],by simp [hw], ?_,?_⟩
      · apply List.pairwise_append.mpr
        simp [hs]
      · rw [cOf_append,hw,hd,he]
        norm_num [cOf]
        ring
    · refine ⟨w ++ [1,1,0],by simp [hw], ?_,?_⟩
      · apply List.pairwise_append.mpr
        refine ⟨hs,by decide,?_⟩
        intro x hx y hy
        have hx' := h1 x hx
        simp at hy
        omega
      · rw [cOf_append,hw,he]
        norm_num [cOf]
        ring

#print axioms bottom_fork
#print axioms bottom_fork_of_cell
#print axioms long_contraction
#print axioms class_five_fork_iff

end RelaxedCollatz.Hole35Light
