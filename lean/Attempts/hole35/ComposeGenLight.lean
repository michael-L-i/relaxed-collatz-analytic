import Attempts.hole35.CycleGapGenLight

/-!
# Track `hole35`, round 471 (ledger A995): composition at general scales, and why it never reaches `2^(s_min)` at the core

Paper: notes §2073–§2076.  AllLow (A994) asks for cycles at every admissible low scale `x ∈ [B_k/D, 2B_k/D)`.  The only
cycle-producing mechanisms in the project are `stair_shift` (`x ↦ 2x`, leaves the low dyadic range) and composition.

* `compose_gen` : `cOf e₁ = q₁·D₁`, `cOf e₂ = q₂·D₂`, `2^c·q₁ = 2^(j₂)·q₂`, `|e₁| = k₁` ⟹
  `cOf (e₁.map (· + c) ++ e₂) = q₂·(3^(k₁+k₂) − 2^(j₁+j₂))` — the composite has scale `q₂`, and the factor scales are tied by
  a power of two (`q₁ = 2^(j₂−c)·q₂`).
* `compose_gen_pow` : if the composite scale is `2^s` then `q₁·2^c = 2^(j₂ + s)`, so **`q₁` is a power of two too**; with
  `cycle_member_lower` on the factor `(j₂,k₂)` this needs `B_(k₂) ≤ 2^s·D₂`, i.e. `s ≥ s_min(j₂,k₂)`.
Consequence (paper): at a best approximant no composite exists at all (A969 `compose_threshold`: a composite's threshold
is below both factors', best approximants hold records); at a multiple `m·g` the point `2^(s_min)` needs
`s_min(m·g) ≥ s_min` of a factor, which fails whenever the scale drops (A984).  So the needed point `2^(s_min)` is never a
composite at the core, and AllLow there has no inductive mechanism — exact obstruction.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem compose_gen {e₁ e₂ : List Nat} {q₁ q₂ j₁ k₁ j₂ k₂ c : Nat}
    (hl₁ : e₁.length = k₁) (hj₁ : 2 ^ j₁ ≤ 3 ^ k₁) (hj₂ : 2 ^ j₂ ≤ 3 ^ k₂)
    (hc₁ : cOf e₁ = q₁ * (3 ^ k₁ - 2 ^ j₁)) (hc₂ : cOf e₂ = q₂ * (3 ^ k₂ - 2 ^ j₂))
    (hq : 2 ^ c * q₁ = 2 ^ j₂ * q₂) :
    cOf (e₁.map (· + c) ++ e₂) = q₂ * (3 ^ (k₁ + k₂) - 2 ^ (j₁ + j₂)) := by
  rw [cOf_append, cOf_map_add, List.length_map, hl₁, hc₁, hc₂, compose_D hj₁ hj₂]
  have : 2 ^ c * (q₁ * (3 ^ k₁ - 2 ^ j₁)) = 2 ^ j₂ * q₂ * (3 ^ k₁ - 2 ^ j₁) := by
    rw [← mul_assoc, hq]
  rw [this]; ring

theorem compose_gen_pow {q₁ q₂ j₂ c s : Nat} (hq : 2 ^ c * q₁ = 2 ^ j₂ * q₂) (hs : q₂ = 2 ^ s) :
    q₁ * 2 ^ c = 2 ^ (j₂ + s) := by
  rw [hs, ← Nat.pow_add] at hq; rw [mul_comm]; exact hq

#print axioms compose_gen
#print axioms compose_gen_pow

end RelaxedCollatz.Hole35Light
