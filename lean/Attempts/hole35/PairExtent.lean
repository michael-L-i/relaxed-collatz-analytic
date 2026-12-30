import Attempts.hole35.PairBudget
import Attempts.hole35.PairMiss

/-! Every nontrivial exact character has a finite initial exponent of nine. -/
namespace RelaxedCollatz.Hole35Light.ReverseFourier.PairState

private theorem factor_nine (a : ℤ) (nz : a ≠ 0) :
    ∃ (r : ℕ) (u : ℤ), ¬ (9:ℤ) ∣ u ∧ a = 9^r*u := by
  by_cases h : (9:ℤ) ∣ a
  · obtain ⟨b,hb⟩ := h
    have bn : b ≠ 0 := by intro e; simp [e] at hb; exact nz hb
    have lt : b.natAbs < a.natAbs := by omega
    obtain ⟨r,u,hu,eq⟩ := factor_nine b bn
    exact ⟨r+1,u,hu,by rw [hb,eq,pow_succ']; ring⟩
  exact ⟨0,a,h,by simp⟩
termination_by a.natAbs

theorem extent {x : PairState} {m : ℕ} (hx : x.Exact m) (hm : 0 < m)
    (_hd : x.white = false) :
    ∃ (r : ℕ) (u : ℤ), 3*r ≤ m ∧ ¬ (9:ℤ) ∣ u ∧ x.Centered m (9^r*u) := by
  have ph : x.phase ^ (2 ^ m) = 1 := by
    rw [phase, ← pow_mul, mul_comm, pow_mul, hx.1, one_pow]
  obtain ⟨a,ha⟩ := centered_exists ph
  have nz : a ≠ 0 := by
    intro e
    exact phase_ne hx hm (by simpa [e,wave,angle] using ha.1)
  obtain ⟨r,u,hu,rfl⟩ := factor_nine a nz
  exact ⟨r,u,black_precision hu ha,hu,ha⟩

#print axioms extent
end RelaxedCollatz.Hole35Light.ReverseFourier.PairState
