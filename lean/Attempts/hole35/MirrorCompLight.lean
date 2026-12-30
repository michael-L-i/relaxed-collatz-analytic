import Attempts.hole35.TowerPow2Light

/-!
# Track `hole35`, round 383 (ledger A907): composition of mirror walks — endpoint reachability reduces to returns

Paper: notes §1789–§1792.  The trap/escape analysis of rounds 378–382 treated every `b' ≤ (3^v + 1)/2^(k+1)`, `3 ∤ b'`,
as a possible off-ray endpoint ("certificate sense").  The actual endpoint set is `{b : MRb k v b}`.  Composition: a
mirror return `1 → 1` (`MR k₁ v₁`) followed by a fixed mirror path `1 → b` (`MRb k₂ v₂ b`) is a mirror path `1 → b`
with `k₁ + k₂` halvings and `v₁ + v₂` triplings (`mrb_comp`).  Hence reachability of any fixed endpoint at large `k`
reduces to the Mersenne-return line `MR` at shifted parameters.

* uses `cOf_append`, `cOf_map_add` (`MersenneLight`).
* `mrb_comp`: `MR k₁ v₁ → MRb k₂ v₂ b → MRb (k₁ + k₂) (v₁ + v₂) b`.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

/-- **Composition**: return `1 → 1`, then path `1 → b`. -/
theorem mrb_comp {k₁ v₁ k₂ v₂ b : Nat} (h₁ : MR k₁ v₁) (h₂ : MRb k₂ v₂ b) : MRb (k₁ + k₂) (v₁ + v₂) b := by
  obtain ⟨l₁, hl₁, hp₁, hb₁, he₁⟩ := h₁
  obtain ⟨l₂, hl₂, hp₂, hb₂, he₂⟩ := h₂
  refine ⟨l₂.map (· + k₁) ++ l₁, ?_, ?_, ?_, ?_⟩
  · simp [hl₁, hl₂]; omega
  · rw [List.pairwise_append]
    refine ⟨?_, hp₁, ?_⟩
    · rw [List.pairwise_map]
      exact hp₂.imp (fun h => by omega)
    · intro a ha c hc
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      have := hb₁ c hc
      omega
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      have := hb₂ y hy; omega
    · have := hb₁ x h; omega
  · rw [cOf_append, cOf_map_add, List.length_map, hl₂, Nat.pow_add, Nat.pow_add]
    -- 2^k₁ cOf l₂ + 3^v₂ cOf l₁ + 2^k₁ 2^k₂ b = 3^v₁ 3^v₂
    have e1 : 2 ^ k₁ * cOf l₂ + 2 ^ k₁ * (2 ^ k₂ * b) = 2 ^ k₁ * 3 ^ v₂ := by rw [← Nat.mul_add, he₂]
    have e2 : 3 ^ v₂ * cOf l₁ + 3 ^ v₂ * 2 ^ k₁ = 3 ^ v₂ * 3 ^ v₁ := by rw [← Nat.mul_add, he₁]
    nlinarith [e1, e2]

/-- Admissibility bound for any mirror path `1 → b`: `2^(k+1)·b ≤ 3^v + 1` (generalizes `mr_rise_lower`). -/
theorem mrb_rise_lower {k v b : Nat} (h : MRb k v b) : 2 * (2 ^ k * b) ≤ 3 ^ v + 1 := by
  obtain ⟨l, hl, _, _, he⟩ := h
  have h1 := cOf_eq l
  have h2 := two_Bq l.length
  rw [hl] at h1 h2
  generalize 2 ^ k * b = P at he ⊢
  omega

/-- **Composition reaches only the lower half** (exact obstruction): an endpoint obtained as return-then-path satisfies
`4·2^(k₁+k₂)·b ≤ (3^v₁ + 1)(3^v₂ + 1)`, i.e. essentially `b ≤ (3^v + 1)/2^(k+2)`, half the admissible range. -/
theorem comp_half_bound {k₁ v₁ k₂ v₂ b : Nat} (h₁ : MR k₁ v₁) (h₂ : MRb k₂ v₂ b) :
    4 * (2 ^ k₁ * (2 ^ k₂ * b)) ≤ (3 ^ v₁ + 1) * (3 ^ v₂ + 1) := by
  have a1 := mr_rise_lower h₁
  have a2 := mrb_rise_lower h₂
  generalize 2 ^ k₁ = A at a1 ⊢
  generalize 2 ^ k₂ * b = B at a2 ⊢
  generalize 3 ^ v₁ + 1 = X at a1 ⊢
  generalize 3 ^ v₂ + 1 = Y at a2 ⊢
  nlinarith

/-- Control: `MR 2 2` (`1 → 2 → 1` twice) composed with the path `1 → 2 → 5` (`MRb 0 2 5`): `MRb 2 4 5`. -/
example : MRb 2 4 5 := by
  have h1 : MR 2 2 := ⟨[1, 0], rfl, by simp, by simp, by decide⟩
  have h2 : MRb 0 2 5 := ⟨[0, 0], rfl, by simp, by simp, by decide⟩
  simpa using mrb_comp h1 h2

#print axioms mrb_comp
#print axioms mrb_rise_lower
#print axioms comp_half_bound

end RelaxedCollatz.Hole35Light
