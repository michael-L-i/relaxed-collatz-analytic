import Attempts.hole35.LineRaiseLight
import Attempts.hole35.StaircaseStepLight

/-!
# Track `hole35`, round 425 (ledger A949): staircase raising for every coefficient — the hole window narrows to slope 12/7

Paper: notes §1957–§1960.  A staircase `cOf e = 2^(s₀)(3^k − 2^j)` (`3^k ≥ 2^j`, A932) raises a coefficient-`K`
half-gap base: `z(K; s + j, v + k) = mOf (e.map (· + E)) + 3^k·z(K; s, v)`, `E = s − 1 − s₀` (coefficient-free;
the doubled digit `[s−3,s−3]` of A948 is the `(3,2)` case).

* `stair_raise` : the general step (rows `+k`, line `+(j − k)`).
* `stair1912_iter` : `p` steps of the `(19, 12)` staircase from any base with head `≤ s − 7`.
* `segment_end_1912` : every two-unit line `b = c + d`, with `d = 7p + q` (`q < 7`): `δ ∈ A` for all
  `c ≥ 11 + 12p + 2q` (base `15 = mOf [2,1,1]` at `(10, 4)`, `K = 13`).  Hence the holes of line `d` satisfy
  `c < 11 + 12⌊d/7⌋ + 2(d mod 7) ≤ (12/7)d + 13`, versus the root at `c ≈ d/log₂(3/2) ≈ 1.7095 d`:
  the window has width `≤ 0.0048 d + O(1)`.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem stair_raise {K z R H s v j k s0 Me : Nat} {e : List Nat} (hp : e.Pairwise (· ≥ ·)) (hlen : e.length = k)
    (hmax : ∀ x ∈ e, x ≤ Me) (hc : cOf e = 2 ^ s0 * (3 ^ k - 2 ^ j)) (hjk : 2 ^ j ≤ 3 ^ k) (hE : s0 + 2 ≤ s)
    (hH : H ≤ s - 1 - s0) (hr : Rep z R H) (hz : 2 * z + 2 ^ s = K * 3 ^ v + 1) :
    ∃ z', Rep z' (R + k) (s - 1 - s0 + Me) ∧ 2 * z' + 2 ^ (s + j) = K * 3 ^ (v + k) + 1 := by
  obtain ⟨l, hpl, hdl, hll, hml⟩ := hr
  set E := s - 1 - s0 with hEdef
  refine ⟨mOf (e.map (· + E) ++ l), ⟨e.map (· + E) ++ l, ?_, ?_, ?_, rfl⟩, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨hp.map _ (fun x y hxy => by omega), hpl, ?_⟩
    intro x hx y hy
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hx
    have := (hdl y hy).2; omega
  · intro y hy
    rcases List.mem_append.mp hy with h | h
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
      have := hmax w hw; omega
    · have := hdl y h; omega
  · simp [hlen]; omega
  · rw [mOf_append, List.length_map, hlen, hml]
    have hmap := cOf_map_add E e
    have heq := cOf_eq (e.map (· + E))
    rw [List.length_map, hlen, hmap, hc] at heq
    have hB := two_Bq k
    have eT : 2 ^ E * 2 ^ s0 = 2 ^ (s - 1) := by rw [← Nat.pow_add]; congr 1; omega
    have e1 : 2 ^ s = 2 * 2 ^ (s - 1) := by rw [← Nat.pow_succ']; congr 1; omega
    have e2 : 2 ^ (s + j) = 2 * 2 ^ (s - 1) * 2 ^ j := by
      rw [show s + j = (s - 1) + j + 1 by omega, Nat.pow_succ, Nat.pow_add]; ring
    have e3 : K * 3 ^ (v + k) = 3 ^ k * (K * 3 ^ v) := by rw [Nat.pow_add]; ring
    rw [← mul_assoc, eT] at heq
    rw [e1] at hz; rw [e2, e3]
    have hsub : 2 ^ (s - 1) * (3 ^ k - 2 ^ j) + 2 ^ (s - 1) * 2 ^ j = 2 ^ (s - 1) * 3 ^ k := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hjk]
    have hzT : 3 ^ k * (2 * z + 2 * 2 ^ (s - 1)) = 3 ^ k * (K * 3 ^ v + 1) := by rw [hz]
    generalize mOf (e.map (· + E)) = X at heq ⊢
    generalize 2 ^ (s - 1) * (3 ^ k - 2 ^ j) = Y at heq hsub
    nlinarith [heq, hsub, hzT, hB]

theorem e1912_pairwise : [14, 12, 12, 9, 8, 3, 3, 2, 2, 2, 0, 0].Pairwise (· ≥ ·) := by decide

theorem stair1912_iter {K zb R s v : Nat} (hs : 8 ≤ s) (hb : Rep zb R (s - 7))
    (hz : 2 * zb + 2 ^ s = K * 3 ^ v + 1) :
    ∀ p, ∃ z, Rep z (R + 12 * p) (s + 19 * p - 7) ∧ 2 * z + 2 ^ (s + 19 * p) = K * 3 ^ (v + 12 * p) + 1 := by
  intro p
  induction p with
  | zero => exact ⟨zb, by simpa using hb, by simpa using hz⟩
  | succ p ih =>
    obtain ⟨z, hr, hzp⟩ := ih
    obtain ⟨z', hr', hz'⟩ := stair_raise (s := s + 19 * p) (Me := 14) e1912_pairwise (by rfl)
      (by decide) stair_19_12 (by norm_num) (by omega) (by omega) hr hzp
    refine ⟨z', hr'.mono (by omega) (by omega), ?_⟩
    rw [show s + 19 * (p + 1) = s + 19 * p + 19 by ring, show v + 12 * (p + 1) = v + 12 * p + 12 by ring]
    exact hz'

theorem base15' : Rep 15 3 3 := ⟨[2, 1, 1], by decide, by decide, by simp, by decide⟩

/-- **Hole window of two-unit lines, slope 12/7**: line `d = 7p + q`, all `c ≥ 11 + 12p + 2q`. -/
theorem segment_end_1912 (p q c δ : Nat) (hc : 11 + 12 * p + 2 * q ≤ c)
    (hδ : 2 * δ = 2 ^ (c + (7 * p + q)) + 3 ^ c + 1) : ∃ e, InA e δ := by
  obtain ⟨z1, hr1, hz1⟩ := stair1912_iter (K := 13) (s := 10) (v := 4) (by norm_num) base15' (by norm_num) p
  obtain ⟨z2, hr2, hz2⟩ := line_raise_iter (K := 13) (s := 10 + 19 * p) (v := 4 + 12 * p) (by omega)
    (hr1.mono le_rfl (by omega)) hz1 q
  exact two_unit_member_K13 (zb := z2) (R := 3 + 12 * p + 2 * q) (sb := 10 + 19 * p + 3 * q)
    (vb := 4 + 12 * p + 2 * q) (i := 3) (j := c - 11 - 12 * p - 2 * q) (by omega) (hr2.mono le_rfl (by omega))
    (by omega) hz2 (by omega) (by omega) (by omega) (by omega) hδ

theorem e10365_pairwise : [68,68,65,62,62,62,62,61,61,61,58,58,58,57,55,54,53,53,53,46,44,43,42,41,39,38,35,34,31,30,29,28,27,26,25,24,23,22,21,21,20,18,17,17,17,16,16,16,16,13,11,10,9,8,8,6,6,5,5,5,5,4,2,0,0].Pairwise (· ≥ ·) := by decide
theorem e10365_max : ∀ x ∈ [68,68,65,62,62,62,62,61,61,61,58,58,58,57,55,54,53,53,53,46,44,43,42,41,39,38,35,34,31,30,29,28,27,26,25,24,23,22,21,21,20,18,17,17,17,16,16,16,16,13,11,10,9,8,8,6,6,5,5,5,5,4,2,0,0], x ≤ 68 := by decide
theorem e10365_len : [68,68,65,62,62,62,62,61,61,61,58,58,58,57,55,54,53,53,53,46,44,43,42,41,39,38,35,34,31,30,29,28,27,26,25,24,23,22,21,21,20,18,17,17,17,16,16,16,16,13,11,10,9,8,8,6,6,5,5,5,5,4,2,0,0].length = 65 := by decide

theorem stair10365_iter {K zb R s v : Nat} (hs : 8 ≤ s) (hb : Rep zb R (s - 7))
    (hz : 2 * zb + 2 ^ s = K * 3 ^ v + 1) :
    ∀ P, ∃ z, Rep z (R + 65 * P) (s + 103 * P - 7) ∧ 2 * z + 2 ^ (s + 103 * P) = K * 3 ^ (v + 65 * P) + 1 := by
  intro P
  induction P with
  | zero => exact ⟨zb, by simpa using hb, by simpa using hz⟩
  | succ P ih =>
    obtain ⟨z, hr, hzp⟩ := ih
    obtain ⟨z', hr', hz'⟩ := stair_raise (s := s + 103 * P) (Me := 68) e10365_pairwise e10365_len
      e10365_max stair_103_65 (by norm_num) (by omega) (by omega) hr hzp
    refine ⟨z', hr'.mono (by omega) (by omega), ?_⟩
    rw [show s + 103 * (P + 1) = s + 103 * P + 103 by ring, show v + 65 * (P + 1) = v + 65 * P + 65 by ring]
    exact hz'

/-- **Hole window, slope 65/38**: line `d = 38P + 7p + q`, all `c ≥ 11 + 65P + 12p + 2q`. -/
theorem segment_end_best (P p q c δ : Nat) (hc : 11 + 65 * P + 12 * p + 2 * q ≤ c)
    (hδ : 2 * δ = 2 ^ (c + (38 * P + 7 * p + q)) + 3 ^ c + 1) : ∃ e, InA e δ := by
  obtain ⟨z0, hr0, hz0⟩ := stair10365_iter (K := 13) (s := 10) (v := 4) (by norm_num) base15' (by norm_num) P
  obtain ⟨z1, hr1, hz1⟩ := stair1912_iter (K := 13) (s := 10 + 103 * P) (v := 4 + 65 * P) (by omega)
    (hr0.mono le_rfl (by omega)) hz0 p
  obtain ⟨z2, hr2, hz2⟩ := line_raise_iter (K := 13) (s := 10 + 103 * P + 19 * p) (v := 4 + 65 * P + 12 * p)
    (by omega) (hr1.mono le_rfl (by omega)) hz1 q
  exact two_unit_member_K13 (zb := z2) (R := 3 + 65 * P + 12 * p + 2 * q) (sb := 10 + 103 * P + 19 * p + 3 * q)
    (vb := 4 + 65 * P + 12 * p + 2 * q) (i := 3) (j := c - 11 - 65 * P - 12 * p - 2 * q) (by omega)
    (hr2.mono le_rfl (by omega)) (by omega) hz2 (by omega) (by omega) (by omega) (by omega) hδ

#print axioms stair_raise
#print axioms segment_end_best
#print axioms stair1912_iter
#print axioms segment_end_1912

end RelaxedCollatz.Hole35Light
