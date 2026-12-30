import Attempts.hole35.RelaxedCycleLight

/-!
# Track `hole35`, round 451 (ledger A975): staircases ⟺ relaxed 3x − 1 cycles (both directions in Lean)

Paper: notes §2025–§2028.  Along a relaxed path (`x ↦ 3x − 1` always, `x ↦ x/2` on evens) from `x` to `y` with `t`
triplings and `h` halvings, `2^h·y + C = 3^t·x` with `C = Σ_i 3^(t−i)·2^(a_i)`, `a_i` = halvings before the `i`-th
tripling (nondecreasing, `≤ h`), i.e. `C = cOf e` for a nonincreasing `e`, `|e| = t`, digits `≤ h`.

* `RR_cOf` : the path invariant.
* `cycle_stair` : `RR q q k j` ⟹ a staircase `cOf e = q·(3^k − 2^j)`, `|e| = k`, nonincreasing, digits `≤ j`.
* `stair_iff_cycle` : with `stair_cycle` (A974): **for `k ≥ 1`, `2^j ≤ 3^k`, `q > 0`: a staircase at `(j,k)` with scale
  `q` exists ⟺ the relaxed 3x − 1 game has a cycle through `q` with exactly `k` triplings and `j` halvings.**
  With `q = 2^s` and `staircase_iff_member` (A932) this is the formal relaxed-game form of SHARP-HIT.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem RR_cOf {x y t h : Nat} (hR : RR x y t h) :
    ∃ e : List Nat, e.length = t ∧ e.Pairwise (· ≥ ·) ∧ (∀ a ∈ e, a ≤ h) ∧ 2 ^ h * y + cOf e = 3 ^ t * x := by
  induction hR with
  | refl x => exact ⟨[], rfl, List.Pairwise.nil, by simp, by simp [cOf]⟩
  | @trip x y t h hx _ ih =>
    obtain ⟨e, hl, hp, hb, heq⟩ := ih
    refine ⟨e ++ [0], by simp [hl], ?_, ?_, ?_⟩
    · rw [List.pairwise_append]; exact ⟨hp, by simp, by simp⟩
    · intro a ha; rcases List.mem_append.mp ha with h1 | h1
      · exact hb a h1
      · simp at h1; omega
    · rw [cOf_append, hl]
      simp only [cOf, pow_zero, mul_zero, zero_add]
      rw [Nat.pow_succ]
      have : 3 ^ t * (3 * x - 1) + 3 ^ t * 1 = 3 ^ t * 3 * x := by
        rw [← Nat.mul_add, show 3 * x - 1 + 1 = 3 * x by omega]; ring
      omega
  | @half x y t h hx _ ih =>
    obtain ⟨e, hl, hp, hb, heq⟩ := ih
    refine ⟨e.map (· + 1), by simp [hl], hp.map _ (fun a b hab => by omega), ?_, ?_⟩
    · intro a ha; obtain ⟨b, hb', rfl⟩ := List.mem_map.mp ha; have := hb b hb'; omega
    · rw [cOf_map_add, pow_one, Nat.pow_succ]
      have hx2 : x = 2 * (x / 2) := by omega
      calc 2 ^ h * 2 * y + 2 * cOf e = 2 * (2 ^ h * y + cOf e) := by ring
        _ = 2 * (3 ^ t * (x / 2)) := by rw [heq]
        _ = 3 ^ t * (2 * (x / 2)) := by ring
        _ = 3 ^ t * x := by rw [← hx2]

theorem cycle_stair {q k j : Nat} (hR : RR q q k j) :
    ∃ e : List Nat, e.length = k ∧ e.Pairwise (· ≥ ·) ∧ (∀ a ∈ e, a ≤ j) ∧ cOf e = q * (3 ^ k - 2 ^ j) := by
  obtain ⟨e, hl, hp, hb, heq⟩ := RR_cOf hR
  refine ⟨e, hl, hp, hb, ?_⟩
  rw [Nat.mul_sub, mul_comm q (3 ^ k), mul_comm q (2 ^ j)]
  omega

theorem stair_iff_cycle {q k j : Nat} (hk : 1 ≤ k) (hjk : 2 ^ j ≤ 3 ^ k) (hq : 0 < q) :
    (∃ e : List Nat, e.length = k ∧ e.Pairwise (· ≥ ·) ∧ (∀ a ∈ e, a ≤ j) ∧ cOf e = q * (3 ^ k - 2 ^ j)) ↔
      RR q q k j := by
  constructor
  · rintro ⟨e, hl, hp, hb, hc⟩
    exact stair_cycle hp hl hk hb hq hjk hc
  · exact cycle_stair

#print axioms RR_cOf
#print axioms cycle_stair
#print axioms stair_iff_cycle

end RelaxedCollatz.Hole35Light
