import Attempts.hole35.CoverLight

/-!
# Track `hole35`, round 359 (ledger A883): the Mersenne family reduces to the repunit ray

Paper: notes §1699.  The Mersenne numbers `2^k − 1` admit no residue-class (safe) certificate (`SafeLight.mersenne_unsafe`).
Here: the backward Terras lift `Reach (3^j c − 1) → Reach (c 2^j − 1)`, the repunit ray `R_(K+1) = 3 R_K + 1`
(`R_K = (3^K − 1)/2`), and the reduction: if infinitely many repunits are reachable, every Mersenne number is.

* `terras_lift`, `repunit_exists`, `repunit_ray`, `mersenne_of_repunit`, `mersenne_of_repunits`.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

/-- One backward Terras step: `x = c·2^(j+1) − 1`, `y = 3c·2^j − 1` (in additive form `3x + 1 = 2y`). -/
theorem lift_one {x y : Nat} (hx : 0 < x) (h : 3 * x + 1 = 2 * y) (hy : Reach y) : Reach x :=
  Reach.third hx (h ▸ Reach.double hy)

/-- **Backward Terras lift** (notes §1699): `Reach (3^j c − 1) → Reach (c·2^j − 1)`. -/
theorem terras_lift : ∀ j c x y : Nat, 1 ≤ c → x + 1 = c * 2 ^ j → y + 1 = 3 ^ j * c → Reach y → Reach x := by
  intro j
  induction j with
  | zero => intro c x y _ hx hy hr; simp at hx hy; rw [show x = y by omega]; exact hr
  | succ j ih =>
    intro c x y hc hx hy hr
    have hP : 1 ≤ c * 2 ^ j := Nat.mul_le_mul hc (Nat.two_pow_pos j)
    have e1 : c * 2 ^ (j + 1) = 2 * (c * 2 ^ j) := by rw [Nat.pow_succ]; ring
    have e2 : 3 ^ (j + 1) * c = 3 ^ j * (3 * c) := by rw [Nat.pow_succ]; ring
    rw [e1] at hx
    rw [e2] at hy
    -- intermediate value x' = 3c·2^j − 1
    have hx' : (3 * (c * 2 ^ j) - 1) + 1 = (3 * c) * 2 ^ j := by
      rw [show 3 * c * 2 ^ j = 3 * (c * 2 ^ j) by ring]; omega
    have hr' := ih (3 * c) (3 * (c * 2 ^ j) - 1) y (by omega) hx' hy hr
    generalize c * 2 ^ j = P at *
    exact lift_one (by omega) (by omega) hr'

theorem repunit_exists : ∀ K : Nat, ∃ R, 2 * R + 1 = 3 ^ K := by
  intro K
  induction K with
  | zero => exact ⟨0, rfl⟩
  | succ K ih =>
    obtain ⟨R, hR⟩ := ih
    exact ⟨3 * R + 1, by rw [Nat.pow_succ, ← hR]; ring⟩

/-- **Repunit ray** (notes §1699): `R_(K+1) = 3 R_K + 1`, so reaching `R_(K+1)` reaches `R_K` (`K ≥ 1`). -/
theorem repunit_ray {R R' K : Nat} (hK : 1 ≤ K) (hR : 2 * R + 1 = 3 ^ K) (hR' : 2 * R' + 1 = 3 ^ (K + 1))
    (h : Reach R') : Reach R := by
  have h3 : 3 ≤ 3 ^ K := by
    have := Nat.pow_le_pow_right (by decide : 0 < 3) hK
    simpa using this
  have e : 3 ^ (K + 1) = 3 * 3 ^ K := by rw [Nat.pow_succ]; ring
  rw [e] at hR'
  generalize 3 ^ K = T at *
  have hRR : R' = 3 * R + 1 := by omega
  exact Reach.third (by omega) (hRR ▸ h)

/-- `Reach R_k → Reach (2^k − 1)`. -/
theorem mersenne_of_repunit {R n k : Nat} (hR : 2 * R + 1 = 3 ^ k) (hn : n + 1 = 2 ^ k) (h : Reach R) : Reach n :=
  terras_lift k 1 n (2 * R) (le_refl 1) (by simpa using hn) (by simpa using hR) (Reach.double h)

/-- **Reduction** (notes §1699): if repunits are reachable arbitrarily far out, every Mersenne number is reachable. -/
theorem mersenne_of_repunits (hray : ∀ k, ∃ K R, k ≤ K ∧ 2 * R + 1 = 3 ^ K ∧ Reach R) :
    ∀ k n, 1 ≤ k → n + 1 = 2 ^ k → Reach n := by
  intro k n hk hn
  obtain ⟨Rk, hRk⟩ := repunit_exists k
  -- descend along the ray from any reachable repunit at index k + d
  have down : ∀ d R, 2 * R + 1 = 3 ^ (k + d) → Reach R → Reach Rk := by
    intro d
    induction d with
    | zero => intro R hR h; rw [Nat.add_zero] at hR
              have : R = Rk := by generalize 3 ^ k = T at hR hRk; omega
              exact this ▸ h
    | succ d ih =>
      intro R hR h
      obtain ⟨R0, hR0⟩ := repunit_exists (k + d)
      exact ih R0 hR0 (repunit_ray (by omega) hR0 (by rw [show k + d + 1 = k + (d + 1) by omega]; exact hR) h)
  obtain ⟨K, R, hkK, hR, hreach⟩ := hray k
  obtain ⟨d, rfl⟩ : ∃ d, K = k + d := ⟨K - k, by omega⟩
  exact mersenne_of_repunit hRk hn (down d R hR hreach)

#print axioms terras_lift
#print axioms repunit_ray
#print axioms mersenne_of_repunits

end RelaxedCollatz.Hole35Light
