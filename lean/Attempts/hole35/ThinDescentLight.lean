import Attempts.hole35.Cert21DescentLight

/-!
# Track `hole35`, round 413 (ledger A937): thin holes are never roots — every thin hole T-descends

Paper: notes §1909–§1912.  The signed-routing theorem (results/relaxed-signed-hole-routing.md, C-R2) needs a signed
S-unit length bound for the admissible THIN holes (`δ ≡ 0, 3 mod 4`) of one class and band.  Thinness interacts with the
root-window anatomy (A923) through `B_k mod 4`:

* `Bq_mod_four_parity` : `B_k % 4 = k % 2` (omega-friendly form of the existing `Bq_mod_four`) (`B_k ≡ 0` for even `k`, `≡ 1` for odd `k`, mod 4).
* `thin_hole_descends` : if `δ` is a thin hole and `δ = 2t + B_k` with `δ < B_(k+2)`, then `t ≡ k (mod 2)` — the
  opposite of the root parity — so `T_descent`'s second alternative holds and `t` is a hole.  **No thin hole is a root.**
In `ζ = 2δ − 1` coordinates each descent step peels one S-unit: `ζ_δ = 2ζ_t + 3^k` (here: `2δ + 2 = 4t + 3^k + 1`).
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem Bq_mod_four_parity : ∀ k, Bq k % 4 = k % 2 := by
  intro k
  have h := Bq_mod_four k
  split_ifs at h with hk <;> omega

theorem thin_hole_descends {δ t k : Nat} (hthin : δ % 4 = 0 ∨ δ % 4 = 3) (he : δ = 2 * t + Bq k)
    (htop : δ < Bq (k + 2)) (hole : ∀ c, ¬ InA c δ) :
    t % 2 = k % 2 ∧ (∀ c, ¬ InA c t) ∧ 2 * δ + 2 = 4 * t + 3 ^ k + 1 := by
  have hb := Bq_mod_four_parity k
  have hpar : t % 2 = k % 2 := by omega
  refine ⟨hpar, T_descent hole he (Or.inr ⟨hpar, by omega⟩), ?_⟩
  have h2 := two_Bq k
  omega

#print axioms Bq_mod_four_parity
#print axioms thin_hole_descends

end RelaxedCollatz.Hole35Light
