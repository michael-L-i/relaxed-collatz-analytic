import Attempts.hole35.CoinBudget
import Attempts.hole35.CoinMiss

/-! Every nontrivial exact character has a finite initial exponent of four. -/
namespace RelaxedCollatz.Hole35Light.Sparse.Coin.PairState

private theorem factor_four (a : ℤ) (nz : a ≠ 0) :
    ∃ (r : ℕ) (u : ℤ), ¬ (4:ℤ) ∣ u ∧ a = 4^r*u := by
  by_cases h : (4:ℤ) ∣ a
  · obtain ⟨b,hb⟩ := h
    have bn : b ≠ 0 := by intro e; simp [e] at hb; exact nz hb
    have lt : b.natAbs < a.natAbs := by omega
    obtain ⟨r,u,hu,eq⟩ := factor_four b bn
    exact ⟨r+1,u,hu,by rw [hb,eq,pow_succ']; ring⟩
  exact ⟨0,a,h,by simp⟩
termination_by a.natAbs

theorem extent {x : PairState} {m : ℕ} (hx : x.Exact m) (hm : 0 < m)
    (_hd : x.white = false) :
    ∃ (r : ℕ) (u : ℤ), 6*r ≤ 5*m ∧ ¬ (4:ℤ) ∣ u ∧ x.Centered m (4^r*u) := by
  have ph : x.phase ^ (3 ^ m) = 1 := by
    rw [phase, ← pow_mul, mul_comm, pow_mul, hx.1, one_pow]
  obtain ⟨a,ha⟩ := centered_exists ph
  have nz : a ≠ 0 := by
    intro e
    exact phase_ne hx hm (by simpa [e,wave,angle] using ha.1)
  obtain ⟨r,u,hu,rfl⟩ := factor_four a nz
  exact ⟨r,u,black_precision hu ha,hu,ha⟩

#print axioms extent
end RelaxedCollatz.Hole35Light.Sparse.Coin.PairState
