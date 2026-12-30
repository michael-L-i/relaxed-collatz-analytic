import Attempts.hole35.PairRun

/-! One guaranteed bright visit before a short horizon. -/
namespace RelaxedCollatz.Hole35Light.ReverseFourier.PairState
open Finset

theorem white_miss {x : PairState} (hc : x.white = true) :
    miss white advance (fun _ => true) 1 1 x = 0 := by
  simp [miss, hc]

private theorem zero_miss (x : PairState) (n : ℕ) :
    miss white advance (fun _ => true) n 0 x = 0 := by
  induction n generalizing x with
  | zero => simp [miss]
  | succ n ih => simp [miss,ih]

private theorem no_run_miss (n : ℕ) (x : PairState)
    (h : ∀ v, List.length v = n → ¬ DarkRun x v) :
    miss white advance (fun _ => true) (n+1) 1 x = 0 := by
  induction n generalizing x with
  | zero =>
    apply white_miss
    cases hc : x.white with
    | true => rfl
    | false => exact False.elim (h [] rfl hc)
  | succ n ih =>
    rw [miss]
    apply sum_eq_zero
    intro i _
    cases hc : x.white with
    | true => simp [zero_miss]
    | false =>
      have ne : ∀ v, List.length v = n → ¬ DarkRun (advance x i) v :=
        fun v hv hd => h (i :: v) (by simp [hv]) (by rw [DarkRun]; exact ⟨hc,hd⟩)
      simp only [Bool.toNat_false,Nat.sub_zero,ih _ ne,mul_zero]

theorem short_miss {x : PairState} {m r : ℕ} {u : ℤ} (hu : ¬ (9:ℤ) ∣ u)
    (hl : r+2 ≤ x.pairs) (hz : x.z^(2^m) = 1) (ha : x.Centered m (9^r*u)) :
    miss white advance (fun _ => true) (r+2) 1 x = 0 := by
  apply no_run_miss (r+1) x
  intro v hv hd
  have h : u ≠ 0 := fun e => hu (e.symm ▸ dvd_zero _)
  have bad := dark_extent hz ha (mul_ne_zero (by norm_num) h) (by omega) hd
  rw [hv,pow_succ] at bad
  obtain ⟨k,hk⟩ := bad
  rw [mul_assoc] at hk
  exact hu ⟨k,mul_left_cancel₀ (by positivity : (9:ℤ)^r ≠ 0) hk⟩

#print axioms short_miss
#print axioms white_miss
end RelaxedCollatz.Hole35Light.ReverseFourier.PairState
