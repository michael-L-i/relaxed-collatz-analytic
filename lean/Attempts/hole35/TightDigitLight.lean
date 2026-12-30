import Attempts.hole35.LeadDescentLight

/-!
# Track `hole35`, round 403 (ledger A927): leading digits of the SHARP-HIT half-gaps at tight steps

Paper: notes §1869–§1872.  For `M = M(a, v)` (`2M + 2^(a+1) = 3^v + 1`, A920):

* non-tight steps: `M = 3·M(a−1, v−1) + 2^(a−1) − 1` — the leading digit `a − 1` with the propagation remainder (`φ(M_a)
  = M_(a−1)`: holes at non-tight steps descend along the chain, type A of A926);
* tight steps (`3^(v−1) + 1 < 2^a`): `tight_phi` — with `2φ + 3·2^(a−2) = 3^(v−1) + 1`, `M = 3φ + 2^(a−3) − 1` and
  **`φ ≡ 2 (mod 3)` is a trivial hole**: tight steps are never type A;
* `tight_digit` — with `2X + 11·2^(a−4) = 3^(v−1) + 1`, `M = 3X + 2^(a−5) − 1`, and `X ∈ A_(a−5)` ⟹ `M ∈ A`
  (`prepend_digit`).  Computed: certifies every tight `a ∈ [10, 60]` except `a = 18, 37` (`r' < 33/16`, where `X < 0`
  and the next digit `a − 7` with coefficient `43` is needed); the sources `a = 5, 8` are exactly the inversions
  (`X ∈ A` with cap `a − 3`).
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

/-- Prepending a leading digit. -/
theorem prepend_digit {h X : Nat} (hX : InA h X) : InA h (3 * X + (2 ^ h - 1)) := by
  obtain ⟨l, hp, hb, hm⟩ := hX
  refine ⟨h :: l, List.Pairwise.cons (fun y hy => hb y hy) hp, fun y hy => ?_, ?_⟩
  · rcases List.mem_cons.mp hy with rfl | hy'
    · exact le_refl _
    · exact hb y hy'
  · simp only [mOf, hm]

theorem tight_phi {a v M φ : Nat} (ha : 3 ≤ a) (hv : 2 ≤ v) (hM : 2 * M + 2 ^ (a + 1) = 3 ^ v + 1)
    (hφ : 2 * φ + 3 * 2 ^ (a - 2) = 3 ^ (v - 1) + 1) : M = 3 * φ + (2 ^ (a - 3) - 1) ∧ φ % 3 = 2 := by
  have e3 : 3 ^ v = 3 * 3 ^ (v - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hP3 : 3 ^ (v - 1) % 3 = 0 := by
    rw [show v - 1 = (v - 2) + 1 by omega, Nat.pow_succ]; exact Nat.mul_mod_left _ _
  have ea : 2 ^ (a + 1) = 16 * 2 ^ (a - 3) := by
    rw [show a + 1 = (a - 3) + 4 by omega, Nat.pow_add]; ring
  have eb : 2 ^ (a - 2) = 2 * 2 ^ (a - 3) := by rw [← Nat.pow_succ']; congr 1; omega
  have h1 : 1 ≤ 2 ^ (a - 3) := Nat.one_le_two_pow
  rw [e3, ea] at hM; rw [eb] at hφ
  generalize 3 ^ (v - 1) = P at hM hφ hP3
  generalize 2 ^ (a - 3) = Q at hM hφ h1 ⊢
  constructor <;> omega

theorem tight_digit {a v M X : Nat} (ha : 5 ≤ a) (hv : 1 ≤ v) (hM : 2 * M + 2 ^ (a + 1) = 3 ^ v + 1)
    (hX : 2 * X + 11 * 2 ^ (a - 4) = 3 ^ (v - 1) + 1) (hA : InA (a - 5) X) : ∃ c, InA c M := by
  have e3 : 3 ^ v = 3 * 3 ^ (v - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have ea : 2 ^ (a + 1) = 64 * 2 ^ (a - 5) := by
    rw [show a + 1 = (a - 5) + 6 by omega, Nat.pow_add]; ring
  have eb : 2 ^ (a - 4) = 2 * 2 ^ (a - 5) := by rw [← Nat.pow_succ']; congr 1; omega
  have h1 : 1 ≤ 2 ^ (a - 5) := Nat.one_le_two_pow
  have key : M = 3 * X + (2 ^ (a - 5) - 1) := by
    rw [e3, ea] at hM; rw [eb] at hX
    generalize 3 ^ (v - 1) = P at hM hX
    generalize 2 ^ (a - 5) = Q at hM hX h1 ⊢
    omega
  exact ⟨a - 5, key ▸ prepend_digit hA⟩

#print axioms prepend_digit
#print axioms tight_phi
#print axioms tight_digit

end RelaxedCollatz.Hole35Light
