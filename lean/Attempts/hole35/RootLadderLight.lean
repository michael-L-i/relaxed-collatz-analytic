import Attempts.hole35.RootWindowLight
import Attempts.hole35.DoubleLight
import Attempts.hole35.ParityLight

/-!
# Track `hole35`, round 400 (ledger A924): a forward handle on root windows — the column ladder

Paper: notes §1857–§1860.  Root windows (A923) are where T-descent says nothing.  Going FORWARD: a root-window number
`H = B_k + 2t` (`t ≥ B_(k+1)`, `t ≢ k mod 2`) has the ladder forms

* rung 2 : `H = 2(2s + B_(k−1)) + B_k`, `s = (t − B_(k−1))/2` — integral exactly because of the root parity;
* rung 3 : `s = 2u + B_(k−2)` when `s ≡ k`, i.e. `H = 2(2(2u + B_(k−2)) + B_(k−1)) + B_k`.

`triple_member` (three increasing columns) and `double_member` (A-rounds 313–) certify `H ∈ A` from `u` resp. `s`:

* `triple_member` : `u ∈ A`, `u ≡ k`, `u < B_(k+2)` ⟹ `2(2(2u + B_k) + B_(k+1)) + B_(k+2) ∈ A`.
* `rw_rung2` / `rw_rung3` : the root-window instances.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem triple_member {u k : Nat} (hu : ∃ c, InA c u) (hpar : u % 2 = k % 2) (hsize : u < Bq (k + 2)) :
    ∃ c, InA c (2 * (2 * (2 * u + Bq k) + Bq (k + 1)) + Bq (k + 2)) := by
  obtain ⟨c, hc⟩ := hu
  obtain ⟨a, hap, _, hac, hlen, hmo⟩ := rows_auto hc hsize hpar
  obtain ⟨b, hbp, _, hbc, hblen, hbmo⟩ := column_rows hap hac hlen
  obtain ⟨b', hbp', _, hbc', hblen', hbmo'⟩ := column_rows hbp hbc (show b.length ≤ k + 1 by omega)
  have h3 := column_success hbp' hbc' (show b'.length ≤ k + 2 by omega)
  rw [hbmo', hbmo, hmo] at h3
  exact ⟨c + 1 + 1 + 1, h3⟩

theorem rw_rung2 {H k s : Nat} (hk : 1 ≤ k) (hH : H = 2 * (2 * s + Bq (k - 1)) + Bq k)
    (hs : ∃ c, InA c s) (hpar : s % 2 = (k - 1) % 2) (hsize : s < Bq (k + 1)) : ∃ c, InA c H := by
  have h := double_member (k := k - 1) hs hpar (by rw [show k - 1 + 2 = k + 1 by omega]; exact hsize)
  rw [show k - 1 + 1 = k by omega] at h
  rw [hH]; exact h

theorem rw_rung3 {H k u : Nat} (hk : 2 ≤ k) (hH : H = 2 * (2 * (2 * u + Bq (k - 2)) + Bq (k - 1)) + Bq k)
    (hu : ∃ c, InA c u) (hpar : u % 2 = (k - 2) % 2) (hsize : u < Bq k) : ∃ c, InA c H := by
  have h := triple_member (k := k - 2) hu hpar (by rw [show k - 2 + 2 = k by omega]; exact hsize)
  rw [show k - 2 + 1 = k - 1 by omega, show k - 2 + 2 = k by omega] at h
  rw [hH]; exact h

#print axioms triple_member
#print axioms rw_rung2
#print axioms rw_rung3

end RelaxedCollatz.Hole35Light
