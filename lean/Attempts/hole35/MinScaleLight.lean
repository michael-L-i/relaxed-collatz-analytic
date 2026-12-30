import Attempts.hole35.RelaxedCycleIffLight

/-!
# Track `hole35`, round 452 (ledger A976): the minimal scale of a staircase — one number per approximant

Paper: notes §2029–§2032.  For a staircase (nonincreasing `e`, `|e| = k`, `cOf e = N`) we have `cOf e = mOf e + B_k`.

* `stair_scale_lower` : `cOf e = N` ⟹ `B_k ≤ N`; so a staircase at scale `2^s` needs `B_k ≤ 2^s·(3^k − 2^j)`
  (in relaxed-game terms: the cycle's power of two is at least `B_k / (3^k − 2^j)`, unbounded along best approximants).
* `stair_of_small_member` : if `X := N − B_k` satisfies `X < B_k` and `X ∈ A`, then some nonincreasing `e` of length `k`
  has `cOf e = N` (pad a representation of `X` with zeros).
Census: all 9 known staircases sit exactly at the minimal scale `s_min = ⌈log₂(B_k/D)⌉`, where `X < B_k`; so at the
minimal scale the staircase question is "`X_(s_min) ∉ Ḡ`" — a single top-band half-gap per approximant (the A932 form).
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem stair_scale_lower {e : List Nat} {N : Nat} (hc : cOf e = N) : Bq e.length ≤ N := by
  rw [← hc, cOf_eq]; omega

theorem stair_of_small_member {k N : Nat} (hB : Bq k ≤ N) (hsmall : N - Bq k < Bq k)
    (hA : ∃ c, InA c (N - Bq k)) :
    ∃ e : List Nat, e.length = k ∧ e.Pairwise (· ≥ ·) ∧ cOf e = N := by
  obtain ⟨c, l, hpl, -, hml⟩ := hA
  obtain ⟨a, z, rfl, ha1, hap⟩ := split_zeros l hpl
  rw [mOf_split] at hml
  have hlen : a.length ≤ k := by
    have h1 := Bq_le_mOf a ha1
    by_contra hcon
    have := Bq_mono (show k ≤ a.length by omega)
    omega
  refine ⟨a ++ List.replicate (k - a.length) 0, by simp; omega, ?_, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨hap, ?_, ?_⟩
    · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
    · intro x _ y hy; rw [List.mem_replicate] at hy; omega
  · have hl : (a ++ List.replicate (k - a.length) 0).length = k := by simp; omega
    rw [cOf_eq, hl, mOf_split]
    omega

#print axioms stair_scale_lower
#print axioms stair_of_small_member

end RelaxedCollatz.Hole35Light
