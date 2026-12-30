import Attempts.hole35.MirrorCompLight
import Attempts.hole35.CellLight

/-!
# Track `hole35`, round 384 (ledger A908): off-ray endpoint reachability = membership of the excess in the stable set

Paper: notes §1793–§1796.  For an off-ray endpoint `b` at `(k, v)` put the **excess** `M` by `M + B_v + 2^k·b = 3^v`
(`M = (3^v + 1)/2 − 2^k b`; `b/B = 1 − 2M/(3^v + 1)` with `B = (3^v + 1)/2^(k+1)`).

* `mrb_iff_inA` : `MRb k v b ↔ InA k M` (for `b ≥ 1`) — endpoint reachability is exactly membership of the excess in the
  level-`k` stable set `A_k` of earlier rounds (`InA`, holes `Ḡ`).
* `hole_blocks_endpoint` : a hole `M` (`∀ c, ¬ InA c M`) makes `b` unreachable at every `k`.
* `top_endpoint_iff` : in the top band `M + 1 < 2^(k+1)` the level cap is automatic (`top_le`):
  `MRb k v b ↔ ∃ c, InA c M`, i.e. **the top endpoints are reachable iff their excess is not a hole**.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem mrb_to_inA {k v b M : Nat} (he : M + Bq v + 2 ^ k * b = 3 ^ v) (h : MRb k v b) : InA k M := by
  obtain ⟨l, hl, hp, hb, hc⟩ := h
  refine ⟨l, hp, hb, ?_⟩
  have h1 := cOf_eq l
  rw [hl] at h1
  generalize 2 ^ k * b = P at he hc
  omega

theorem inA_to_mrb {k v b M : Nat} (hb1 : 1 ≤ b) (he : M + Bq v + 2 ^ k * b = 3 ^ v) (hA : InA k M) :
    MRb k v b := by
  have hP : 1 ≤ 2 ^ k * b := Nat.le_trans hb1 (Nat.le_mul_of_pos_left b (Nat.two_pow_pos k))
  have hB := two_Bq v
  have hq : M < Bq (v + 1) := by
    simp only [Bq]
    generalize 2 ^ k * b = P at he hP
    omega
  obtain ⟨l, hl, hp, hlk, hm⟩ := truncate hA hq
  refine ⟨l, hl, hp, hlk, ?_⟩
  have h1 := cOf_eq l
  rw [hl] at h1
  omega

/-- **Endpoint reachability ⟺ the excess lies in `A_k`.** -/
theorem mrb_iff_inA {k v b M : Nat} (hb1 : 1 ≤ b) (he : M + Bq v + 2 ^ k * b = 3 ^ v) :
    MRb k v b ↔ InA k M :=
  ⟨mrb_to_inA he, inA_to_mrb hb1 he⟩

/-- **Hole obstruction**: an endpoint whose excess is a hole is unreachable. -/
theorem hole_blocks_endpoint {k v b M : Nat} (he : M + Bq v + 2 ^ k * b = 3 ^ v) (hole : ∀ c, ¬ InA c M) :
    ¬ MRb k v b :=
  fun h => hole k (mrb_to_inA he h)

/-- **Top band**: if `M + 1 < 2^(k+1)`, the level cap `≤ k` is automatic, so the endpoint is reachable iff `M` is not a
hole. -/
theorem top_endpoint_iff {k v b M : Nat} (hb1 : 1 ≤ b) (he : M + Bq v + 2 ^ k * b = 3 ^ v)
    (htop : M + 1 < 2 ^ (k + 1)) : MRb k v b ↔ ∃ c, InA c M := by
  constructor
  · intro h; exact ⟨k, mrb_to_inA he h⟩
  · rintro ⟨c, l, hp, -, hm⟩
    refine inA_to_mrb hb1 he ⟨l, hp, fun x hx => ?_, hm⟩
    have h1 := top_le l hp x hx
    rw [hm] at h1
    by_contra hc
    have : 2 ^ (k + 1) ≤ 2 ^ x := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

#print axioms mrb_iff_inA
#print axioms hole_blocks_endpoint
#print axioms top_endpoint_iff

end RelaxedCollatz.Hole35Light
