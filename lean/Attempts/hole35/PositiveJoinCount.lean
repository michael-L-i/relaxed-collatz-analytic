import Attempts.hole35.JunctionLight
import RelaxedCollatz.CertB
import RelaxedCollatz.Forward

/-! Local positive-path and counting inputs to C-R67. -/
namespace RelaxedCollatz.Hole35Light

theorem positive_join_steps {v q a h z : ℕ}
    (he : 3 ^ a * v + (z + Bq a) = 2 ^ h * q)
    (hs : z < Bq a) (hc : z + 1 < 2 ^ (h + 1))
    (hm : ∃ c, InA c z) : Steps v q a h := by
  obtain ⟨e, hl, hp, hd⟩ := stair_of_small_member
    (k := a) (N := z + Bq a) (by omega) (by omega) (by simpa using hm)
  have cap : ∀ x ∈ e, x ≤ h := by
    cases e with
    | nil => simp
    | cons r t =>
      intro x hx
      have := digit_bound hp x hx
      have hB : Bq a = 3 * Bq t.length + 1 := by rw [← hl]; rfl
      by_contra hn
      have hpow : 2 ^ (h + 1) ≤ 2 ^ x := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have hs' := staircase_steps e hp v h q cap (by rw [hl, hd, he])
  simpa only [hl] using hs'

theorem positive_clock_iff {v q a h z : ℕ}
    (he : 3 ^ a * v + (z + Bq a) = 2 ^ h * q)
    (hs : z < Bq a) (hc : z + 1 < 2 ^ (h + 1)) :
    (∃ c, InA c z) ↔ Steps v q a h := by
  refine ⟨positive_join_steps he hs hc, ?_⟩
  intro path
  obtain ⟨l, hl, hp, hb, hw⟩ := steps_staircase path
  rw [cOf_eq, hl] at hw
  exact ⟨h, l, hp, hb, by omega⟩

/-- The open, normalized band supplies both caps automatically. -/
theorem band_clock_iff {v q a h z : ℕ} (hq : q ≤ v)
    (he : 3 ^ a * v + (z + Bq a) = 2 ^ h * q)
    (hs : 2 * z + 1 < 3 ^ a) :
    (∃ c, InA c z) ↔ Steps v q a h := by
  have hb := two_Bq a
  have hr : 3 ^ a < 2 ^ h := by
    by_contra! h
    have hu := Nat.mul_le_mul h hq
    omega
  apply positive_clock_iff he (by omega)
  rw [pow_succ]
  omega

theorem clock_fwd {n m i j : ℕ} (hw : Steps n m i j) : Fwd n m := by
  induction hw with
  | refl => exact .refl _
  | triple _ ih => exact .triple ih
  | half h _ ih => exact .half h ih

theorem positive_join {v q a h z : ℕ}
    (he : 3 ^ a * v + (z + Bq a) = 2 ^ h * q)
    (hs : z < Bq a) (hc : z + 1 < 2 ^ (h + 1))
    (hm : ∃ c, InA c z) : Fwd v q := by
  exact clock_fwd (positive_join_steps he hs hc hm)

/-- A forbidden pair rules out every staircase at every compatible clock. -/
theorem forbidden_band {v q a h z : ℕ} (hq : q ≤ v) (hn : ¬ Fwd v q)
    (he : 3 ^ a * v + (z + Bq a) = 2 ^ h * q)
    (hs : 2 * z + 1 < 3 ^ a) : ¬ ∃ c, InA c z :=
  fun hm => hn (clock_fwd ((band_clock_iff hq he hs).mp hm))

theorem bad_good_hole {v q a h z : ℕ} (hv : 0 < v) (hb : ¬RelaxedCollatz.Reach v)
    (hg : RelaxedCollatz.Reach q)
    (he : 3 ^ a * v + (z + Bq a) = 2 ^ h * q)
    (hs : z < Bq a) (hc : z + 1 < 2 ^ (h + 1)) : ¬ ∃ c, InA c z := by
  intro hm
  exact hb (reach_of_fwd (positive_join he hs hc hm) hv hg)

def GoodNode (n : ℕ) : Prop := RelaxedCollatz.Reach n ∧ Node n

open Classical in
theorem count_good_nodes (X : ℕ) :
    (124215612 : ℝ) / (1000000000 * 30) * ((X : ℝ) / 5) ^ ((4 : ℝ) / 5) - 1 / 30
      ≤ (((Finset.range (X + 1)).filter GoodNode).card : ℝ) :=
  count_B GoodNode
    (fun _ hw => ⟨walkE_reach reach_five _ hw, walkE_node node_five _ hw⟩) X

#print axioms band_clock_iff
#print axioms forbidden_band
#print axioms positive_join
#print axioms bad_good_hole
#print axioms count_good_nodes

end RelaxedCollatz.Hole35Light
