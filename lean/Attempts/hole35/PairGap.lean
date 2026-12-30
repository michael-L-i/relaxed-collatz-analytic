import Attempts.hole35.PairResidue

/-! Uniform strict Fourier gap at every nontrivial binary character.
This only forces one effective cancellation. Decay needs more visits. -/
namespace RelaxedCollatz.Hole35Light.ReverseFourier
open Finset
noncomputable section
namespace PairState

theorem bright_gap {x : PairState} (h : x.white = true) : x.value ≤ ratio := by
  apply (renew x).trans
  calc
    _ ≤ ∑ w, weight w * charge x.white w := by
      apply sum_le_sum
      intro w _
      exact mul_le_of_le_one_right (mul_nonneg (weight_nonneg w) (charge_mem _ _).1)
        (poly_norm _ (x.advance w).unit)
    _ = ratio := by rw [mean_charge,h]; rfl

theorem force_gap {x : PairState} {m : ℕ} {a : ℤ}
    (hx : x.Centered m a) (nz : a ≠ 0) (root : x.z^(2^m) = 1)
    (h : ℕ) (live : h < x.pairs) (bound : |a| < 9^h) : x.value ≤ ratio := by
  induction h generalizing x m a with
  | zero =>
    rw [pow_zero] at bound
    have := abs_pos.mpr nz
    omega
  | succ h ih =>
    cases da : x.white with
    | true => exact bright_gap da
    | false =>
      have small := small_of_dark hx (by omega) da
      have hm : 4 < m := by
        by_contra! u
        have := pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) u
        have pos := abs_pos.mpr nz
        norm_num at this
        omega
      apply (renew x).trans
      calc
        _ ≤ ∑ w, weight w * charge x.white w * ratio := by
          apply sum_le_sum
          intro w _
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (weight_nonneg _) (charge_mem _ _).1)
          have le : w.val ≤ m := by omega
          have e : (x.advance w).z^(2^(m-w.val)) = 1 := by
            simp only [advance,← pow_mul,← pow_add,Nat.add_sub_of_le le,root]
          have p : (x.advance w).phase^(2^(m-w.val)) = 1 := by
            unfold phase
            rw [← pow_mul,mul_comm,pow_mul,e,one_pow]
          obtain ⟨b,hb⟩ := centered_exists p
          cases db : (x.advance w).white with
          | true => exact bright_gap db
          | false =>
            have eq := dark_step (by omega : 2 ≤ x.pairs)
              (show x.Centered (m-w.val+w.val) a by rw [Nat.sub_add_cancel le]; exact hx)
              hb da db
            apply ih hb (by omega) e (by simp [advance]; omega)
            rw [← eq,abs_mul,pow_succ] at bound
            norm_num at bound
            omega
        _ = ratio := by rw [← sum_mul,mean_charge,da]; simp

end PairState

theorem uniform_gap {m d : ℕ} {ξ : ℂ} (hξ : ξ^(2^m) = 1) (ne : ξ ≠ 1)
    (hd : m < d) : ‖transform (2*d) m ξ‖ ≤ ratio := by
  obtain ⟨z,hz,u,e⟩ := root_lift hξ (2*d)
  let x : PairState := ⟨d,z,u⟩
  have p : x.phase^(2^m) = 1 := by
    unfold PairState.phase
    rw [← pow_mul,mul_comm,pow_mul,show x.z^(2^m) = 1 from hz,one_pow]
  obtain ⟨a,ha⟩ := PairState.centered_exists p
  have nz : a ≠ 0 := by
    intro h
    have eq := ha.1
    rw [h] at eq
    simp [wave,angle] at eq
    apply ne
    rw [← e,show 2*d = 2*(d-1)+2 by omega,pow_add,pow_mul]
    change (x.phase ^ (3^2 : ℕ))⁻¹ = 1
    rw [eq,one_pow,inv_one]
  rw [← e,transform_eq _ _ hz]
  apply PairState.force_gap ha nz hz m hd
  have := ha.2
  have le := pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 2) (by norm_num : (2:ℤ) ≤ 9) m
  have pos := abs_pos.mpr nz
  omega

/-- The limiting coefficient stays uniformly inside the unit disk. -/
theorem limit_gap {m : ℕ} {ξ : ℂ} (hξ : ξ^(2^m) = 1) (ne : ξ ≠ 1) :
    ∃ t : ℂ, Filter.Tendsto (fun d => transform d m ξ) Filter.atTop (nhds t) ∧
      ‖t‖ ≤ ratio ∧ ratio < 1 := by
  obtain ⟨t,ht⟩ := transform_limit hξ
  refine ⟨t,ht,?_,ratio_mem.2⟩
  have h : Filter.Tendsto (fun d : ℕ => 2*d) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_mono (f := fun d : ℕ => d) (fun _ => by omega)
    exact Filter.tendsto_id
  apply le_of_tendsto (ht.comp h).norm
  filter_upwards [Filter.eventually_gt_atTop m] with d hd
  exact uniform_gap hξ ne hd

#print axioms uniform_gap
#print axioms limit_gap
end
end RelaxedCollatz.Hole35Light.ReverseFourier
