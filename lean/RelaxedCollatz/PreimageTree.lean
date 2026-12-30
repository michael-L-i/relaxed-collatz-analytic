import RelaxedCollatz.Density

/-!
# The full preimage tree below `5`

Nodes are odd numbers not divisible by `3`.  A node `a` has a child
`(2 ^ i * a - 1) / 3` for every `i ≥ 1` with `2 ^ i * a ≡ 4, 7 mod 9`
(including `i = 1`, where the child is smaller than the parent).
Different valid words from the root `5` end at different numbers.
-/

namespace RelaxedCollatz

/-- Nodes: odd and not divisible by `3`. -/
def Node (a : ℕ) : Prop := a % 2 = 1 ∧ a % 3 ≠ 0

/-- Exponent `i` gives a child of `a` that is again a node. -/
def Valid (a i : ℕ) : Prop := 1 ≤ i ∧ ((2 ^ i * a) % 9 = 4 ∨ (2 ^ i * a) % 9 = 7)

instance (a i : ℕ) : Decidable (Valid a i) := by unfold Valid; infer_instance

theorem child_node {a i : ℕ} (hv : Valid a i) : Node (child a i) ∧ 0 < child a i := by
  obtain ⟨h1, hm⟩ := hv
  have he := child_eq hm
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have h2 : 2 ^ (k + 1) * a = 2 * (2 ^ k * a) := by rw [pow_succ]; ring
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega

/-- Follow a word of exponents from `a`; the head of the list is the last step. -/
def walkE (a : ℕ) : List ℕ → ℕ
  | [] => a
  | i :: w => child (walkE a w) i

/-- Every step of the word is valid. -/
def ValidW (a : ℕ) : List ℕ → Prop
  | [] => True
  | i :: w => Valid (walkE a w) i ∧ ValidW a w

theorem walkE_node {a : ℕ} (ha : Node a) : ∀ w : List ℕ, ValidW a w → Node (walkE a w)
  | [], _ => ha
  | _ :: _, hv => (child_node hv.1).1

theorem walkE_pos {a : ℕ} (ha : 0 < a) : ∀ w : List ℕ, ValidW a w → 0 < walkE a w
  | [], _ => ha
  | _ :: _, hv => (child_node hv.1).2

theorem walkE_reach {a : ℕ} (hr : Reach a) : ∀ w : List ℕ, ValidW a w → Reach (walkE a w)
  | [], _ => hr
  | i :: w, hv => by
    have e := child_eq hv.1.2
    refine Reach.third (x := child (walkE a w) i) (child_node hv.1).2 ?_
    rw [e]
    exact (walkE_reach hr w hv.2).two_pow_mul _

theorem node_five : Node 5 := ⟨by norm_num, by norm_num⟩

/-- No valid word from `5` ends at `1`. -/
theorem walkE_ne_one : ∀ w : List ℕ, ValidW 5 w → walkE 5 w ≠ 1
  | [], _ => by simp [walkE]
  | i :: w, hv => by
    intro h
    have e := child_eq hv.1.2
    change child (walkE 5 w) i = 1 at h
    rw [h] at e
    have hb := walkE_node node_five w hv.2
    have := pow_odd_unique 2 i 1 (walkE 5 w) (by norm_num) hb.1 (by rw [← e]; norm_num)
    exact walkE_ne_one w hv.2 this.2.symm

/-- Different valid words from `5` end at different numbers. -/
theorem walkE_inj : ∀ w w' : List ℕ, ValidW 5 w → ValidW 5 w' →
    walkE 5 w = walkE 5 w' → w = w' := by
  have mixed : ∀ (i : ℕ) (u : List ℕ), ValidW 5 (i :: u) → walkE 5 (i :: u) ≠ 5 := by
    intro i u hv h
    have e := child_eq hv.1.2
    change child (walkE 5 u) i = 5 at h
    rw [h] at e
    have hb := walkE_node node_five u hv.2
    have := pow_odd_unique 4 i 1 (walkE 5 u) (by norm_num) hb.1 (by rw [← e]; norm_num)
    exact walkE_ne_one u hv.2 this.2.symm
  intro w
  induction w with
  | nil =>
    intro w' _ hv' h
    cases w' with
    | nil => rfl
    | cons i u => exact absurd h.symm (mixed i u hv')
  | cons i u ih =>
    intro w' hv hv' h
    cases w' with
    | nil => exact absurd h (mixed i u hv)
    | cons i' u' =>
      have hb := walkE_node node_five u hv.2
      have hb' := walkE_node node_five u' hv'.2
      have e := child_eq hv.1.2
      have e' := child_eq hv'.1.2
      change child (walkE 5 u) i = child (walkE 5 u') i' at h
      rw [h] at e
      obtain ⟨hii, hbb⟩ := pow_odd_unique _ _ _ _ hb.1 hb'.1 (e.symm.trans e')
      rw [ih u' hv.2 hv'.2 hbb, hii]

/-- `n` reaches `1` under the ordinary Collatz map. -/
def Reaches1 (n : ℕ) : Prop := ∃ k : ℕ, step^[k] n = 1

theorem step_two_pow_mul (i a : ℕ) : step^[i] (2 ^ i * a) = a := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    have h : step (2 ^ (i + 1) * a) = 2 ^ i * a := by
      have e : 2 ^ (i + 1) * a = 2 * (2 ^ i * a) := by rw [pow_succ]; ring
      unfold step
      rw [e]
      split <;> omega
    rw [h, ih]

theorem reaches1_child {a i : ℕ} (hv : Valid a i) (h : Reaches1 a) : Reaches1 (child a i) := by
  obtain ⟨k, hk⟩ := h
  have e := child_eq hv.2
  have hodd := (child_node hv).1.1
  have hs : step (child a i) = 2 ^ i * a := by
    unfold step
    split <;> omega
  refine ⟨k + (i + 1), ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_succ_apply, hs, step_two_pow_mul, hk]

theorem reaches1_five : Reaches1 5 := ⟨5, by decide⟩

theorem walkE_reaches1 : ∀ w : List ℕ, ValidW 5 w → Reaches1 (walkE 5 w)
  | [], _ => reaches1_five
  | _ :: w, hv => reaches1_child hv.1 (walkE_reaches1 w hv.2)

theorem Reaches1.reach {n : ℕ} (hn : 0 < n) (h : Reaches1 n) : Reach n := by
  obtain ⟨k, hk⟩ := h
  exact reach_of_iterate k n hn hk

end RelaxedCollatz
