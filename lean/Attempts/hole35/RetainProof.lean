import Attempts.hole35.RetainMass
import Attempts.hole35.RetainGrowth
import Attempts.hole35.SelectedBundle
import Attempts.hole35.MixIncrement

/-! The binary estimate of the relaxed reduction. -/
namespace RelaxedCollatz.Hole35Light.ReverseWord.Selected.Retain
open Filter Finset

private theorem size (j : ℕ) (hj : 200 ≤ j) : (2:ℝ)*d j+1 ≤ 130*(j:ℝ)^3 := by
  rw [depth]
  have r : j^2 ≤ j^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have s : 2*(32*j*(j+1))+1 ≤ 130*j^3 := by nlinarith
  exact_mod_cast s

set_option maxHeartbeats 600000 in
theorem word_bound : WordBound := by
  obtain ⟨B,hb⟩ := offset_uniform 130 le_rfl
  let K : ℝ := B + 130
  have large : 130 ≤ K := by unfold K; simp
  apply wordBound_bundle (b := b) density_period density_mass
    (p := 1/2) (K := K) (by norm_num) (by linarith)
    (fun _ _ h => length h) (cut hb) (Eventually.of_forall mass)
  filter_upwards [eventually_ge_atTop 200,increment_bound (K := K) (by linarith)] with j hj hi
  have ht : (2:ℝ)*d j+1 ≤ K*j^3 := by
    exact (size j hj).trans (mul_le_mul_of_nonneg_right large (by positivity))
  apply block_step_bundle (Γ := Γ) (j := j) (d := d) (b := b) (A := accepted j)
    (Ω := 1/(2:ℝ)^(j^2)) density_period _ (by rw [Γ])
    (fun _ h => length h) _ (fun _ h => sharp h) (by positivity) ht _ hi
  · intro u hu
    rw [accepted,mem_filter] at hu
    exact all_len hu.1
  · intro w hw
    exact_mod_cast hb j (by omega) w hw
  · unfold K
    linarith only [window hj]

#print axioms word_bound
end RelaxedCollatz.Hole35Light.ReverseWord.Selected.Retain
