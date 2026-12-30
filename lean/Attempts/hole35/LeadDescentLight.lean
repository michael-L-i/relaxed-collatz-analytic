import Attempts.hole35.LadderCeilingLight

/-!
# Track `hole35`, round 402 (ledger A926): leading-digit descent — every hole maps to a smaller hole

Paper: notes §1865–§1868.  Beyond the size ceiling of root windows (A925) membership needs digit-size information.  The
natural size-free tool is the leading digit: for `H` and `h` with `2^h ≤ H + 1`, `3 ∣ H + 1 − 2^h`, put
`X = (H + 1 − 2^h)/3`.

* `hole_leading_descent` : if `H` is a hole and `X + 1 ≤ 2^h` (automatic for the largest admissible `h`), then `X` is a
  hole — otherwise prepending the digit `h` to a representation of `X` (all digits `≤ h` by `top_le`) represents `H`.

With `h = h_max` (largest `h` of the right parity, `2^h ≤ H + 1`), `φ(H) = X < 2^(h_max)` is always a hole.  Census
(A926): every admissible hole `< 2^18` either descends to a smaller NONTRIVIAL hole (via `φ`, 34%, or via the next
lowering `X_(h−2) = φ(H) + 2^(h−2)` when `φ(H) ≡ 2`, 45%) or is a forced INVERSION (21%).
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem hole_leading_descent {H h X : Nat} (hole : ∀ c, ¬ InA c H) (hX : 3 * X + (2 ^ h - 1) = H)
    (hsmall : X + 1 ≤ 2 ^ h) : ∀ c, ¬ InA c X := by
  rintro c ⟨l, hp, -, hm⟩
  apply hole (max c h)
  refine ⟨h :: l, List.Pairwise.cons (fun y hy => ?_) hp, fun y hy => ?_, ?_⟩
  · have h1 := top_le l hp y hy
    rw [hm] at h1
    by_contra hc
    have : 2 ^ (h + 1) ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.pow_succ] at this
    have : 1 ≤ 2 ^ h := Nat.one_le_two_pow
    omega
  · rcases List.mem_cons.mp hy with rfl | hy'
    · exact le_max_right _ _
    · have h1 := top_le l hp y hy'
      rw [hm] at h1
      have hyh : y ≤ h := by
        by_contra hc
        have : 2 ^ (h + 1) ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [Nat.pow_succ] at this
        have : 1 ≤ 2 ^ h := Nat.one_le_two_pow
        omega
      exact le_trans hyh (le_max_right _ _)
  · simp only [mOf, hm]; omega

#print axioms hole_leading_descent

end RelaxedCollatz.Hole35Light
