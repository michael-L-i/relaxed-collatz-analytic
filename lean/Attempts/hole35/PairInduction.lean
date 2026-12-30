import Attempts.hole35.PairBudget

namespace RelaxedCollatz.Hole35Light.ReverseFourier.PairState
noncomputable section

def Boundary (d m : ℕ) : ℝ := 2^m * (49/144)^d

def Estimate (A : ℕ) (C : ℝ) (x : PairState) (m : ℕ) : Prop :=
  x.value ≤ C/(m:ℝ)^A + Boundary x.pairs m

def Certificate (A m : ℕ) (x : PairState) : Prop :=
  ∃ (h k t : ℕ) (ε : ℝ), 0 < h ∧ h ≤ x.pairs ∧ t < m ∧
    (t = 4*h ∨ t = 9*m/10) ∧ 0 ≤ ε ∧
    (ratio^k + misses h k x)*(m:ℝ)^A ≤ (1-ε)*((m-t:ℕ):ℝ)^A ∧
    (m:ℝ)^A * (1/2^(9*m/10) * (49/9)^h) ≤ ε

theorem boundary_large {d m : ℕ} (l : 2*d ≤ m) : 1 ≤ Boundary d m := by
  have a : (2:ℝ)^(2*d) ≤ 2^m := pow_le_pow_right₀ (by norm_num) l
  have b : (1/4:ℝ)^d ≤ (49/144)^d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
  apply le_trans _ (mul_le_mul a b (by positivity) (by positivity))
  rw [pow_mul,← mul_pow]
  norm_num

theorem step_bound {A m : ℕ} {x : PairState} {C : ℝ}
    (hc : 1 ≤ C) (hx : x.Exact m) (cert : Certificate A m x)
    (ih : ∀ y : PairState, y.pairs < x.pairs → ∀ j, y.Exact j → 0 < j → Estimate A C y j) :
    Estimate A C x m := by
  obtain ⟨h,k,t,ε,hp,hh,ht,ht',he,q,r⟩ := cert
  have cp : 0 < C := by linarith
  have mp : 0 < m := by omega
  have tp : 0 < m-t := by omega
  let B := C/((m-t:ℕ):ℝ)^A
  let E := Boundary (x.pairs-h) m
  let D : ℝ := 1/2^(9*m/10)
  have bp : 0 ≤ B := by unfold B; positivity
  have ep : 0 ≤ E := by unfold E Boundary; positivity
  have dp : 0 ≤ D := by unfold D; positivity
  have last : ∀ v : List (Fin 5), v.length = h →
      (travel x v).value ≤ B + (E / 2^spent v + D * 2^spent v) := by
    intro v hv
    obtain ⟨p,_,s⟩ := travel_data x v
    rw [hv] at p s
    by_cases ls : spent v ≤ t
    · have u := ih (travel x v) (by omega) _ (exact_travel hx v (by omega)) (by omega)
      apply le_trans u
      apply add_le_add
      · exact div_le_div_of_nonneg_left cp.le (by positivity)
          (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show m-t ≤ m-spent v by omega)) A)
      · apply le_add_of_le_of_nonneg _ (by positivity)
        unfold E Boundary
        rw [p,le_div_iff₀ (by positivity),mul_right_comm,← pow_add,Nat.sub_add_cancel (by omega : spent v ≤ m)]
    · have g : 1 ≤ D * 2^spent v := by
        unfold D
        rw [one_div,le_inv_mul_iff₀ (by positivity),mul_one]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      exact (poly_norm _ (travel x v).unit).trans (by
        have : 0 ≤ E / 2^spent v := by positivity
        linarith)
  have g := billed h k x bp ep dp last
  have f : E * (49/144)^h = Boundary x.pairs m := by
    unfold E Boundary
    rw [mul_assoc,← pow_add,Nat.sub_add_cancel hh]
  rw [f] at g
  have qb : bills h k x * (m:ℝ)^A ≤ (1-ε)*((m-t:ℕ):ℝ)^A :=
    le_trans (mul_le_mul_of_nonneg_right
      (add_le_add_left (chargedTail_le white advance h k x) _) (by positivity)) q
  have z : B * bills h k x * (m:ℝ)^A ≤ C*(1-ε) := by
    unfold B
    rw [mul_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left qb cp.le
  apply le_trans g
  rw [← add_assoc,add_right_comm,add_le_add_iff_right]
  apply (le_div_iff₀ (by positivity)).2
  unfold D
  linarith only [z,r,mul_le_mul_of_nonneg_right hc he]


theorem decay_of_cert (A M : ℕ)
    (cert : ∀ x : PairState, ∀ m, x.Exact m → M ≤ m → m < 2*x.pairs → Certificate A m x) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : PairState) (m : ℕ), x.Exact m → 0 < m → Estimate A C x m := by
  let C := ((M:ℝ)+1)^A
  have hc : 1 ≤ C := one_le_pow₀ (by simp)
  refine ⟨C,hc,?_⟩
  intro x m hx hm
  generalize hd : x.pairs = d
  induction d using Nat.strong_induction_on generalizing x m with
  | ind d ih =>
    by_cases l : 2*x.pairs ≤ m
    · apply (poly_norm _ x.unit).trans
      exact le_add_of_nonneg_of_le (div_nonneg (by linarith) (by positivity)) (boundary_large l)
    by_cases u : M ≤ m
    · apply step_bound hc hx (cert x m hx u (by omega))
      exact fun y hy j hj jp => ih y.pairs (by omega) y j hj jp rfl
    apply (poly_norm _ x.unit).trans
    apply le_add_of_le_of_nonneg _ (by unfold Boundary; positivity)
    rw [le_div_iff₀ (by positivity),one_mul]
    exact pow_le_pow_left₀ (by positivity)
      (by have a : (m:ℝ) ≤ M := by exact_mod_cast (by omega : m ≤ M)
          linarith) A

#print axioms decay_of_cert
end
end RelaxedCollatz.Hole35Light.ReverseFourier.PairState
