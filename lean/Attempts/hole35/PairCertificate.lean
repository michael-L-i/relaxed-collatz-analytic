import Attempts.hole35.PairInduction
import Attempts.hole35.PairExtent
import Attempts.hole35.PairMissBlocks
import Attempts.hole35.PairShort
import Attempts.hole35.PairGrowth

/-! Choose a horizon separately for each state, with uniform thresholds. -/
namespace RelaxedCollatz.Hole35Light.ReverseFourier.PairState
open Filter Topology

private theorem long_scale (A m : ℕ) {b ε : ℝ}
    (hb : b ≤ 2*(1/(4*10^A:ℝ))) (he : ε ≤ 1/2) :
    b * (m:ℝ)^A ≤ (1-ε) * ((m-9*m/10:ℕ):ℝ)^A := by
  have l : (m:ℝ) ≤ 10 * ((m-9*m/10:ℕ):ℝ) := by
    exact_mod_cast (show m ≤ 10*(m-9*m/10) by omega)
  apply (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (m:ℝ)^A)).trans
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) l A)
    (by positivity : 0 ≤ 2*(1/(4*10^A:ℝ)))).trans
  rw [mul_pow,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have : 2*(1/(4*10^A:ℝ))*10^A = 1/2 := by field_simp <;> norm_num
  linarith

theorem decay (A : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : PairState) (m : ℕ),
    x.Exact m → 0 < m → x.value ≤ C/(m:ℝ)^A + 2^m * (49/144)^x.pairs := by
  let ε := (1-ratio)/2
  let η := 1/(4*10^A:ℝ)
  have he : 0 < ε := by unfold ε; linarith [ratio_mem.2]
  have hη : 0 < η := by unfold η; positivity
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one ratio_mem.1.le ratio_mem.2
  obtain ⟨k,hk⟩ := (lim.eventually (gt_mem_nhds hη)).exists
  change ratio^k < η at hk
  obtain ⟨p,n,hp,missed⟩ := dark_miss k η hη
  let P := n+p+2
  obtain ⟨M,tail⟩ := tail_small A P he
  obtain ⟨N,short⟩ := short_small A P he (by unfold ε; linarith [ratio_mem.2])
  apply decay_of_cert A (M+N+6*P+1)
  intro x m hx hm hd
  have ps : 2 ≤ P := by unfold P; omega
  have small : ∀ h, 0 < h → h ≤ P → misses h 1 x = 0 → Certificate A m x := by
    intro h hh hl e
    refine ⟨h,1,4*h,ε,hh,by omega,by omega,Or.inl rfl,he.le,?_,tail m h (by omega) (by omega)⟩
    rw [e,add_zero,pow_one]
    exact short m h (by omega) hl
  cases hw : x.white with
  | true => exact small 1 (by decide) (by omega) (white_miss hw)
  | false =>
    obtain ⟨r,u,hr,hu,ha⟩ := extent hx (by omega) hw
    have ep : P = n+p+2 := rfl
    by_cases h : n ≤ r
    · have l : r+p ≤ x.pairs := by omega
      refine ⟨r+p,k,9*m/10,ε,by omega,l,by omega,Or.inr rfl,he.le,?_,
        tail m _ (by omega) (by omega)⟩
      have v : misses (r+p) k x < η := missed h hu l hx.1 ha hw
      apply long_scale
      · change _ ≤ 2*η
        linarith
      · unfold ε
        linarith [ratio_mem.1]
    · exact small (r+2) (by omega) (by omega) (short_miss hu (by omega) hx.1 ha)

#print axioms decay
end RelaxedCollatz.Hole35Light.ReverseFourier.PairState
