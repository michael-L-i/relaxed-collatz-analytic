import Attempts.hole35.CoinRetain
import Attempts.hole35.OrdinarySmooth

/-! The selected coin prefixes have contracting slopes and bounded offsets. -/
namespace RelaxedCollatz.Hole35Light.Sparse.Coin.Retain

theorem costs {j : ℕ} {v : Word} (hv : v ∈ Γ j) :
    ones v ≤ 150 * (j*(j+1)) := by
  induction j generalizing v with
  | zero => simp [Γ] at hv; simp [hv,ones]
  | succ j ih =>
    obtain ⟨u,w,rfl,_,hu,hw⟩ := split hv
    rw [ones_append]
    nlinarith [ih hw]

theorem contraction {j : ℕ} {v : Word} (hv : v ∈ Γ j) :
    scale (ones v) (d j) ≤ 1/2^(j^2) := by
  rw [scale,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    depth, mul_assoc 250]
  have e : j^2 ≤ j*(j+1) := by nlinarith
  apply (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (costs hv))
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) e) (by positivity) (by positivity)).trans
  rw [pow_mul,pow_mul (2:ℝ) 250,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

private theorem crude (w : Word) : num w ≤ 4^w.length := by
  induction w with
  | nil => simp [num]
  | cons i w ih =>
    rw [num,List.length_cons,pow_succ]
    have e : 3^ones w ≤ 4^w.length :=
      (pow_le_pow_right₀ (by decide : 1 ≤ (3:ℕ)) (ones_le w)).trans
        (Nat.pow_le_pow_left (by decide) _)
    have h := Nat.mul_le_mul (by omega : i.val ≤ 1) e
    omega

private theorem geometric (j N : ℕ) (hN : 64000 ≤ N) :
    (1/2^(j^2):ℝ) * 2^b j ≤ 2^N / 2^(j+1) := by
  rw [one_div, inv_mul_eq_div,div_le_div_iff₀ (by positivity) (by positivity),
    ← pow_add,← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  unfold b
  have h : 500*(1+(j:ℤ))+(j+1) ≤ (N:ℤ)+j^2 := by
    have hn : (64000:ℤ) ≤ N := by exact_mod_cast hN
    nlinarith [sq_nonneg (2*(j:ℤ)-501)]
  exact_mod_cast h


private theorem controlled {N : ℕ} (hN : 64000 ≤ N)
    (j : ℕ) (v : Word) (hv : v ∈ Γ j) :
    (num v:ℝ) / 2^d j + 2^N / 2^j ≤ 2^N := by
  induction j generalizing v with
  | zero => simp [Γ] at hv; simp [hv,num]
  | succ j ih =>
    obtain ⟨u,w,rfl,hu,_,hw⟩ := split hv
    have h : (num u:ℝ) / 2^b j ≤ 2^b j := by
      rw [div_le_iff₀ (by positivity), ← mul_pow, show (2:ℝ)*2 = 4 by norm_num]
      have t := crude u
      rw [hu] at t
      exact_mod_cast t
    have r := (mul_le_mul (contraction hw) h (by positivity) (by positivity)).trans
      (geometric j N hN)
    have e : (num (u ++ w):ℝ) / 2^d (j+1) =
        (num w:ℝ) / 2^d j + scale (ones w) (d j) * ((num u:ℝ) / 2^b j) := by
      rw [num_append,hu,d,pow_add,scale]
      push_cast
      field_simp
    rw [e]
    have t : (2:ℝ)^N / 2^j = 2 * (2^N / 2^(j+1)) := by rw [pow_succ]; field_simp
    linarith only [r,ih w hw,t]

theorem offsets : ∃ B : ℕ, ∀ j, ∀ v ∈ Γ j, num v ≤ 2^(d j)*B := by
  obtain ⟨N,hN⟩ : ∃ N : ℕ, 64000 ≤ N := ⟨_,le_rfl⟩
  refine ⟨2^N,fun j v hv => ?_⟩
  have c := (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 2^N / 2^j)).trans
    (controlled hN j v hv)
  rw [div_le_iff₀ (by positivity),mul_comm] at c
  exact_mod_cast c

#print axioms contraction
#print axioms offsets
end RelaxedCollatz.Hole35Light.Sparse.Coin.Retain
