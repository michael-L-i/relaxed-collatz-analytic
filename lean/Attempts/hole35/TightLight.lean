import Attempts.hole35.MirrorCostLight

/-!
# Track `hole35`, round 366 (ledger A890): window propagation and the pair shift for mirror returns

Paper: notes §1729–§1732.
* `MRb k v b`: a mirror walk `1 → b` with `k` halvings and `v` triplings (`cOf l + 2^k b = 3^v`); `MR k v = MRb k v 1`.
* `offray_steps_b`: the off-ray step for a general endpoint `b` (round 364's reviewer noted it was paper-only):
  `2^k − 1` reaches `3^v − b` with `v` triplings and `k` halvings.
* `mr_propagate`: `MR k v → MR (k+1) (v+1)` (append the loop `1 → 2 → 1`).  Hence window positions `1, 2` at `k + 1`
  follow from the window at `k`; only position `0` at *tight* steps (`v_b(k+1) = v_b(k)`) is new.
* `mrb2_iff`: `MRb k v 2 ↔ MR (k+1) v` (every return to `1` ends with `2 → 1`; the exponent bound is forced mod 3).
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

/-- Mirror walk `1 → b` with `k` halvings and `v` triplings, as a staircase identity. -/
def MRb (k v b : Nat) : Prop :=
  ∃ l : List Nat, l.length = v ∧ l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, x ≤ k) ∧ cOf l + 2 ^ k * b = 3 ^ v

theorem MRb_one_iff (k v : Nat) : MRb k v 1 ↔ MR k v := by
  simp [MRb, MR]

/-- **Off-ray step, general endpoint.** -/
theorem offray_steps_b {k v b n m : Nat} (hn : n + 1 = 2 ^ k) (hm : m + b = 3 ^ v) (h : MRb k v b) :
    Steps n m v k := by
  obtain ⟨l, hl, hp, hb, he⟩ := h
  refine (reach_identity n m v k).mpr ⟨l, hl, hp, hb, ?_⟩
  have e1 : 3 ^ v * n + cOf l + 3 ^ v = 3 ^ v * 2 ^ k + cOf l := by rw [← hn]; ring
  have e2 : 2 ^ k * m + 3 ^ v = 3 ^ v * 2 ^ k + cOf l := by
    have : 2 ^ k * m + 3 ^ v = 2 ^ k * (m + b) + cOf l := by rw [← he]; ring
    rw [this, hm]; ring
  exact Nat.add_right_cancel (e1.trans e2.symm)

/-- **Window propagation**: append the loop `1 → 2 → 1`. -/
theorem mr_propagate {k v : Nat} (h : MR k v) : MR (k + 1) (v + 1) := by
  obtain ⟨l, hl, hp, hb, he⟩ := h
  refine ⟨k :: l, by simp [hl], ?_, ?_, ?_⟩
  · exact List.Pairwise.cons (fun x hx => hb x hx) hp
  · intro x hx
    rcases List.mem_cons.mp hx with h1 | h1
    · omega
    · have := hb x h1; omega
  · simp only [cOf]
    have e1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
    have e2 : 3 ^ (v + 1) = 3 * 3 ^ v := by rw [Nat.pow_succ]; ring
    rw [e1, e2, ← he]; ring

/-- **Pair shift**: a mirror walk `1 → 2` with `k` halvings is the same as a return `1 → 1` with `k + 1`. -/
theorem mrb2_iff (k v : Nat) : MRb k v 2 ↔ MR (k + 1) v := by
  constructor
  · rintro ⟨l, hl, hp, hb, he⟩
    refine ⟨l, hl, hp, fun x hx => by have := hb x hx; omega, ?_⟩
    rw [Nat.pow_succ]; linarith
  · rintro ⟨l, hl, hp, hb, he⟩
    cases l with
    | nil =>
      simp at hl; subst hl
      simp [cOf] at he
    | cons h t =>
      have hpt := List.pairwise_cons.mp hp
      have hhk : h ≤ k := by
        have hh := hb h List.mem_cons_self
        by_contra hne
        have hh' : h = k + 1 := by omega
        subst hh'
        simp only [cOf, List.length_cons] at he hl
        rw [← hl, Nat.pow_succ] at he
        have hm := two_pow_mod_three (k + 1 + 1)
        have e : 2 ^ (k + 1) + 2 ^ (k + 1) = 2 ^ (k + 1 + 1) := by ring
        omega
      refine ⟨h :: t, hl, hp, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with h1 | h1
        · omega
        · have := hpt.1 x h1; omega
      · rw [Nat.pow_succ] at he; linarith

/-- Control: `MR 10 7` propagates to `MR 11 8`, and `MRb 10 7 2 ↔ MR 11 7`. -/
example : MR 11 8 := mr_propagate MR_10_7

#print axioms offray_steps_b
#print axioms mr_propagate
#print axioms mrb2_iff

end RelaxedCollatz.Hole35Light
