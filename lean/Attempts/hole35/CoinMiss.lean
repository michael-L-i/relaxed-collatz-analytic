import Attempts.hole35.CoinRun

/-! A dark interval after a prefix forces an exceptional consumption.
The proof covers exhausted states, where the centered phase is zero. -/
namespace RelaxedCollatz.Hole35Light.Sparse.Coin.PairState
open Finset
open scoped Classical
noncomputable section

def visits (x : PairState) : List (Fin 3) → ℕ
  | [] => 0
  | w::v => x.white.toNat + visits (x.advance w) v

theorem visits_append (x : PairState) (v w : List (Fin 3)) :
    x.visits (v ++ w) = x.visits v + (x.travel v).visits w := by
  induction v generalizing x with
  | nil => simp [visits, travel]
  | cons i v ih =>
    simp only [List.cons_append, visits, ih, add_assoc]
    rfl

theorem visits_zero {x : PairState} {i : Fin 3} {v : List (Fin 3)}
    (h : x.visits (i :: v) = 0) : x.white = false := by
  rw [visits] at h
  cases hw : x.white <;> simp [hw] at h ⊢

theorem dark_run_of_zero {x : PairState} (v : List (Fin 3)) (i : Fin 3)
    (h : x.visits (v ++ [i]) = 0) : x.DarkRun v := by
  induction v generalizing x with
  | nil => exact visits_zero h
  | cons j v ih =>
    rw [List.cons_append] at h
    exact ⟨visits_zero h, ih (Nat.add_eq_zero_iff.mp (show _ + _ = 0 from h)).2⟩

theorem travel_z (x : PairState) (v : List (Fin 3)) :
    (travel x v).z = x.z ^ (3 ^ spent v) := by
  induction v generalizing x with
  | nil => simp [spent,travel]
  | cons i v ih =>
    rw [show travel x (i::v) = travel (advance x i) v from rfl, ih]
    simp only [advance, spent, List.map_cons, List.sum_cons, pow_add, pow_mul]

theorem travel_live (x : PairState) (v : List (Fin 3)) :
    (travel x v).pairs = x.pairs - v.length := by
  induction v generalizing x with
  | nil => simp [travel]
  | cons i v ih =>
    rw [show travel x (i::v) = travel (advance x i) v from rfl, ih]
    simp only [advance, List.length_cons]
    omega

theorem travel_root {x : PairState} {m : ℕ} (root : x.z ^ (3 ^ m) = 1)
    (v : List (Fin 3)) (le : spent v ≤ m) :
    (travel x v).z ^ (3 ^ (m - spent v)) = 1 := by
  rw [travel_z, ← pow_mul, ← pow_add, Nat.add_sub_of_le le, root]

theorem dark_return {x : PairState} {m R : ℕ} (root : x.z ^ (3 ^ m) = 1)
    {v w : List (Fin 3)} (le : spent v ≤ m)
    (live : v.length + (R+1) ≤ x.pairs)
    (len : w.length = R+1) (zero : (travel x v).visits w = 0) :
    ∃ b : ℤ, (travel x v).Centered (m - spent v) b ∧
      (travel x v).white = false ∧ 4 ^ R ∣ b := by
  have rt := travel_root root v le
  have ph : (travel x v).phase ^ (3 ^ (m - spent v)) = 1 := by
    rw [phase, ← pow_mul, mul_comm, pow_mul, rt, one_pow]
  obtain ⟨b,hb⟩ := centered_exists ph
  have ex : ∃ t : List (Fin 3), ∃ i : Fin 3, w = t ++ [i] := by
    cases h : w.reverse with
    | nil => simp at h; simp [h] at len
    | cons i t => exact ⟨t.reverse,i,by simpa using (congrArg List.reverse h)⟩
  obtain ⟨t,i,rfl⟩ := ex
  have run := dark_run_of_zero t i zero
  refine ⟨b,hb,dark_first run,?_⟩
  by_cases nz : b = 0
  · simp [nz]
  have hlen : t.length = R := by simpa using len
  rw [← hlen]
  exact dark_extent rt hb nz (by rw [travel_live]; omega) run

theorem black_precision {x : PairState} {m r : ℕ} {u : ℤ}
    (hu : ¬ (4:ℤ) ∣ u) (ha : x.Centered m (4 ^ r * u)) : 6*r ≤ 5*m := by
  suffices (3:ℤ)^(6*r) ≤ 3^(5*m) by
    by_contra! lt
    exact (not_lt_of_ge this) (pow_lt_pow_right₀ (by norm_num : (1:ℤ)<3) lt)
  have hpos : 1 ≤ |u| := by
    have hne : u ≠ 0 := by intro h; simp [h] at hu
    have := abs_pos.mpr hne
    omega
  have le : (4:ℤ)^r ≤ 3^m := by
    calc
      (4:ℤ)^r ≤ |4^r*u| := by
        rw [abs_mul, abs_of_pos (by positivity : (0:ℤ) < 4^r)]
        exact le_mul_of_one_le_right (by positivity) hpos
      _ ≤ _ := by have := ha.2; have := abs_nonneg (4^r*u); omega
  calc
    (3:ℤ)^(6*r) ≤ 4^(5*r) := by
      rw [pow_mul,pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ 3^(5*m) := by
      rw [mul_comm 5 r,mul_comm 5 m,pow_mul,pow_mul]
      exact pow_le_pow_left₀ (by positivity) le _

theorem spent_bound (v : List (Fin 3)) : spent v ≤ 2*v.length := by
  induction v with
  | nil => simp [spent]
  | cons i v ih =>
    rw [show spent (i::v) = i.val + spent v by simp [spent], List.length_cons]
    omega

#print axioms dark_return
#print axioms black_precision

end
end RelaxedCollatz.Hole35Light.Sparse.Coin.PairState
