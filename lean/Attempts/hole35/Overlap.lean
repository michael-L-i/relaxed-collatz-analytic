import Attempts.hole35.ReverseDensity

/-! C-R71. Two closely aligned dilated intervals cannot carry opposite
majorities of the required strengths. -/
namespace RelaxedCollatz.Hole35Light.Sparse
open Finset

private theorem scale {M a b u v : ℕ}
    (_hM : 0 < M) (ha : M ≤ a) (hb : b < 2 * M)
    (h : 4 * (a * u) ≤ (4 * b + 1) * v) : u ≤ 2 * v := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 * a by omega)
  rw [mul_assoc]
  apply h.trans
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem overlap {M a b u v : ℕ} (hM : 0 < M)
    (ha : M ≤ a) (ha' : a < 2 * M) (hb : M ≤ b) (hb' : b < 2 * M)
    (_hu : 0 < u) (_hv : 0 < v)
    (hab : 4 * (a * u) ≤ (4 * b + 1) * v)
    (hba : 4 * (b * v) ≤ (4 * a + 1) * u)
    (P : ℕ → Prop) [DecidablePred P]
    (hleft : 16 * ((Ico (a * u) ((a + 1) * u)).filter (fun n => ¬ P n)).card < u)
    (hright : 16 * ((Ico (b * v) ((b + 1) * v)).filter P).card < v) : False := by
  have huv := scale hM ha hb' hab
  have hvu := scale hM hb ha' hba
  let I := Ico (max (a * u) (b * v)) (min ((a + 1) * u) ((b + 1) * v))
  let L := (Ico (a * u) ((a + 1) * u)).filter (fun n => ¬ P n)
  let R := (Ico (b * v) ((b + 1) * v)).filter P
  have sub : I ⊆ L ∪ R := by
    intro n hn
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hn
    obtain ⟨hl, hr⟩ := max_le_iff.mp hlo
    obtain ⟨hl', hr'⟩ := lt_min_iff.mp hhi
    apply mem_union.mpr
    by_cases h : P n
    · exact .inr (mem_filter.mpr ⟨mem_Ico.mpr ⟨hr, hr'⟩, h⟩)
    · exact .inl (mem_filter.mpr ⟨mem_Ico.mpr ⟨hl, hl'⟩, h⟩)
  have hc := (card_le_card sub).trans (card_union_le L R)
  change 16 * L.card < u at hleft
  change 16 * R.card < v at hright
  unfold I at hc
  rw [Nat.card_Ico, add_mul, add_mul, one_mul, one_mul] at hc
  rw [add_mul, one_mul, mul_assoc] at hab hba
  omega

#print axioms overlap
end RelaxedCollatz.Hole35Light.Sparse
