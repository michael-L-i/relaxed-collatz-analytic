import Attempts.hole35.MersenneLight

/-!
# Track `hole35`, round 298 (ledger A822): columns = row counts, the T-descent lemma (all levels)

Paper statements: notes §1436 (T-descent lemma), §1475 (lift identity), §1399/§1407 (row parity, size bound).
`InA c q` (from `MersenneLight`) is capped membership; `q ∈ A` means `∃ c, InA c q`.

* `mOf_lift`   : `mOf (l.map (·+1)) = 2·mOf l + B_(len l)` (lifting every row = the inverse of `T`).
* `Bq_add`, `Bq_add_two` : `B_(m+r) = B_m + 3^m B_r`; `B_(c+2) = B_c + 4·3^c` (the lift identity `π_(c−2) = π_c + 2·3^(c−2)`).
* `split_zeros`    : a non-increasing list is (nonzero part) ++ zeros.
* `mOf_parity`, `Bq_le_mOf` : with all rows nonzero, `mOf a ≡ len a (mod 2)` and `B_(len a) ≤ mOf a`.
* `column_success` : if `t` has a representation with at most `k` nonzero rows, then `2t + B_k ∈ A`.
* `T_descent`      : **if `h = 2t + B_k` is a hole and (`t < B_(k+1)`, or `t ≡ k (mod 2)` and `t < B_(k+2)`), then `t` is a hole.**
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem mOf_lift (l : List Nat) : mOf (l.map (· + 1)) = 2 * mOf l + Bq l.length := by
  induction l with
  | nil => simp [mOf, Bq]
  | cons a t ih =>
    have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    simp only [List.map_cons, mOf, ih, List.length_cons, Bq, Nat.pow_succ]
    omega

theorem Bq_add (m r : Nat) : Bq (m + r) = Bq m + 3 ^ m * Bq r := by
  induction m with
  | zero => simp [Bq]
  | succ m ih =>
    rw [Nat.succ_add, Bq, ih, Bq, Nat.pow_succ]; ring

theorem Bq_add_two (c : Nat) : Bq (c + 2) = Bq c + 4 * 3 ^ c := by
  rw [Bq_add]; simp [Bq]; ring

theorem mOf_replicate_one (r : Nat) : mOf (List.replicate r 1) = Bq r := by
  induction r with
  | zero => simp [mOf, Bq]
  | succ r ih => simp [List.replicate_succ, mOf, ih, Bq]

theorem Bq_strictMono {m n : Nat} (h : m < n) : Bq m < Bq n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
    · have := ih h'; simp only [Bq]; omega
    · subst h'; simp only [Bq]; omega

theorem le_of_Bq_lt {m n : Nat} (h : Bq m < Bq (n + 1)) : m ≤ n := by
  by_contra hc
  have : Bq (n + 1) ≤ Bq m := by
    rcases Nat.eq_or_lt_of_le (show n + 1 ≤ m by omega) with e | e
    · rw [e]
    · exact Nat.le_of_lt (Bq_strictMono e)
  omega

theorem split_zeros : ∀ l : List Nat, l.Pairwise (· ≥ ·) →
    ∃ a z, l = a ++ List.replicate z 0 ∧ (∀ x ∈ a, 1 ≤ x) ∧ a.Pairwise (· ≥ ·) := by
  intro l
  induction l with
  | nil => intro _; exact ⟨[], 0, by simp, by simp, List.Pairwise.nil⟩
  | cons x t ih =>
    intro hp
    rw [List.pairwise_cons] at hp
    obtain ⟨hx, ht⟩ := hp
    rcases Nat.eq_zero_or_pos x with h0 | h0
    · -- x = 0, so every element of t is 0
      refine ⟨[], t.length + 1, ?_, by simp, List.Pairwise.nil⟩
      have hz : ∀ b ∈ t, b = 0 := fun b hb => by have := hx b hb; omega
      have ht' : t = List.replicate t.length 0 := List.eq_replicate_iff.mpr ⟨rfl, hz⟩
      subst h0
      simp only [List.nil_append, List.replicate_succ]
      exact congrArg (List.cons 0) ht'
    · obtain ⟨a, z, rfl, ha, hap⟩ := ih ht
      refine ⟨x :: a, z, by simp, ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with e | e
        · omega
        · exact ha y e
      · rw [List.pairwise_cons]
        exact ⟨fun b hb => hx b (List.mem_append_left _ hb), hap⟩

theorem mOf_split (a : List Nat) (z : Nat) : mOf (a ++ List.replicate z 0) = mOf a := by
  rw [mOf_append, mOf_replicate_zero]; simp

theorem mOf_parity (a : List Nat) (h : ∀ x ∈ a, 1 ≤ x) : mOf a % 2 = a.length % 2 := by
  induction a with
  | nil => simp [mOf]
  | cons x t ih =>
    have hx : 1 ≤ x := h x (by simp)
    have iht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have h2 : 2 ^ x % 2 = 0 := by
      obtain ⟨b, rfl⟩ : ∃ b, x = b + 1 := ⟨x - 1, by omega⟩
      rw [Nat.pow_succ]; omega
    have h1 : 1 ≤ 2 ^ x := Nat.one_le_two_pow
    simp only [mOf, List.length_cons]
    omega

theorem Bq_le_mOf (a : List Nat) (h : ∀ x ∈ a, 1 ≤ x) : Bq a.length ≤ mOf a := by
  induction a with
  | nil => simp [mOf, Bq]
  | cons x t ih =>
    have hx : 1 ≤ x := h x (by simp)
    have iht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have h2 : 2 ≤ 2 ^ x := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hx
      simpa using this
    simp only [mOf, List.length_cons, Bq]
    omega

/-- **Column success.** A representation of `t` with at most `k` nonzero rows gives `2t + B_k ∈ A`. -/
theorem column_success {a : List Nat} {c k : Nat} (hap : a.Pairwise (· ≥ ·)) (hb : ∀ x ∈ a, x ≤ c)
    (hk : a.length ≤ k) : InA (c + 1) (2 * mOf a + Bq k) := by
  refine ⟨a.map (· + 1) ++ List.replicate (k - a.length) 1, ?_, ?_, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨hap.map _ (fun x y hxy => Nat.add_le_add_right hxy 1), ?_, ?_⟩
    · exact List.pairwise_replicate.mpr (Or.inr (le_refl 1))
    · intro x hx y hy
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
      have := List.eq_of_mem_replicate hy
      omega
  · intro x hx
    rcases List.mem_append.mp hx with h1 | h1
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h1
      have := hb u hu; omega
    · have := List.eq_of_mem_replicate h1; omega
  · rw [mOf_append, mOf_lift, mOf_replicate_one, List.length_map]
    have e := Bq_add a.length (k - a.length)
    rw [show a.length + (k - a.length) = k by omega] at e
    omega

/-- **T-descent lemma (all levels).** If `h = 2t + B_k` is a hole and either `t < B_(k+1)` (lower band) or
`t ≡ k (mod 2)` and `t < B_(k+2)` (thin parity), then `t` is a hole. -/
theorem T_descent {h t k : Nat} (hh : ∀ c, ¬ InA c h) (he : h = 2 * t + Bq k)
    (hs : t < Bq (k + 1) ∨ (t % 2 = k % 2 ∧ t < Bq (k + 2))) : ∀ c, ¬ InA c t := by
  intro c ⟨l, hp, hb, hl⟩
  obtain ⟨a, z, rfl, ha1, hap⟩ := split_zeros l hp
  rw [mOf_split] at hl
  have hbnd := Bq_le_mOf a ha1
  have hpar := mOf_parity a ha1
  have hk : a.length ≤ k := by
    rcases hs with h1 | ⟨h2, h3⟩
    · exact le_of_Bq_lt (by omega)
    · have h3' : t < Bq (k + 1 + 1) := h3
      have := le_of_Bq_lt (show Bq a.length < Bq (k + 1 + 1) by omega)
      omega
  have hbA : ∀ x ∈ a, x ≤ c := fun x hx => hb x (List.mem_append_left _ hx)
  have := column_success hap hbA hk
  rw [hl, ← he] at this
  exact hh (c + 1) this

/-- Contrapositive form: membership ascends along a column under the size condition. -/
theorem ascend_member {h t k : Nat} (ht : ∃ c, InA c t) (he : h = 2 * t + Bq k)
    (hs : t < Bq (k + 1) ∨ (t % 2 = k % 2 ∧ t < Bq (k + 2))) : ∃ c, InA c h := by
  by_contra hn
  have hh : ∀ c, ¬ InA c h := fun c hc => hn ⟨c, hc⟩
  obtain ⟨c, hc⟩ := ht
  exact T_descent hh he hs c hc

theorem small_member {h : Nat} (h9 : h < 9) (h3 : h % 3 ≠ 2) : ∃ c, InA c h := by
  have : h = 0 ∨ h = 1 ∨ h = 3 ∨ h = 4 ∨ h = 6 ∨ h = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, [], List.Pairwise.nil, by simp, by simp [mOf]⟩
  · exact ⟨1, [1], by simp, by simp, by simp [mOf]⟩
  · exact ⟨2, [2], by simp, by simp, by simp [mOf]⟩
  · exact ⟨1, [1, 1], by decide, by simp, by simp [mOf]⟩
  · exact ⟨2, [2, 1], by decide, by simp, by simp [mOf]⟩
  · exact ⟨3, [3], by simp, by simp, by simp [mOf]⟩

/-- **Lower-band certificate** (notes §1442): a chain of columns `h = 2t + B_k`, each satisfying the size condition,
ending at a small number `≢ 2 (mod 3)`. -/
inductive LB : Nat → Prop
  | small {h : Nat} : h < 9 → h % 3 ≠ 2 → LB h
  | step {h t k : Nat} : h = 2 * t + Bq k → (t < Bq (k + 1) ∨ (t % 2 = k % 2 ∧ t < Bq (k + 2))) → LB t → LB h

/-- **LBC (all levels).** Every certified number is a member. -/
theorem LB_member {h : Nat} (hl : LB h) : ∃ c, InA c h := by
  induction hl with
  | small h9 h3 => exact small_member h9 h3
  | step he hs _ ih => exact ascend_member ih he hs

/-- Example (notes §1444): the round-289 shape solution `174 = 2·67 + B_4`, `67 = 2·27 + B_3`, `27 = 2·7 + B_3`, `7 < 9`. -/
example : ∃ c, InA c 174 := by
  apply LB_member
  refine LB.step (t := 67) (k := 4) (by decide) (Or.inl (by decide)) ?_
  refine LB.step (t := 27) (k := 3) (by decide) (Or.inr ⟨by decide, by decide⟩) ?_
  exact LB.step (t := 7) (k := 3) (by decide) (Or.inr ⟨by decide, by decide⟩) (LB.small (by decide) (by decide))

#print axioms ascend_member
#print axioms LB_member
#print axioms mOf_lift
#print axioms Bq_add_two
#print axioms column_success
#print axioms T_descent

end RelaxedCollatz.Hole35Light
