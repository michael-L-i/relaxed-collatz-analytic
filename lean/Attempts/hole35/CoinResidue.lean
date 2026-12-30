import Attempts.hole35.CoinState
import Attempts.hole35.CoinGap

/-! Relate complex phases of finite words to the small-integer test in
the black-run estimate. -/
namespace RelaxedCollatz.Hole35Light.Sparse.Coin
noncomputable section

def angle (m : ℕ) (a : ℤ) : ℝ := Real.pi * a / 3^m
def wave (m : ℕ) (a : ℤ) : ℂ := Complex.exp ((-2 * angle m a : ℝ) * Complex.I)

theorem wave_congr {m : ℕ} {a b : ℤ} (h : wave m a = wave m b) :
    (3:ℤ)^m ∣ b - a := by
  obtain ⟨n,e⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have f := congrArg Complex.im e
  simp only [Complex.add_im,Complex.mul_I_im,Complex.ofReal_re] at f
  simp at f
  unfold angle at f
  refine ⟨n,?_⟩
  have he : (b:ℝ) - a = 3^m * (n:ℝ) := by
    field_simp at f
    linarith
  exact_mod_cast he

theorem wave_pow (m : ℕ) (a : ℤ) (w : ℕ) : wave (m+w) a ^ (3^w) = wave m a := by
  unfold wave angle
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  rw [pow_add]
  field_simp

theorem wave_four (m : ℕ) (a : ℤ) : wave m a ^ 4 = wave m (4*a) := by
  unfold wave angle
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

namespace PairState

def Centered (x : PairState) (m : ℕ) (a : ℤ) : Prop :=
  x.phase = wave m a ∧ 2*|a| ≤ 3^m

theorem small_of_dark {x : PairState} {m : ℕ} {a : ℤ}
    (hx : x.Centered m a) (live : 0 < x.pairs) (dark : x.white = false) :
    1000 * |a| ≤ 3^m := by
  by_contra! h
  have t : (3:ℝ)^m < 1000 * |(a:ℝ)| := by exact_mod_cast h
  have u : 2 * |(a:ℝ)| ≤ 3^m := by exact_mod_cast hx.2
  have mag : |angle m a| = Real.pi * |(a:ℝ)| / 3^m := by
    rw [angle,abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (by positivity : (0:ℝ)<3^m)]
  have lo : Real.pi / 1000 ≤ |angle m a| := by
    rw [mag,div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith [mul_lt_mul_of_pos_left t Real.pi_pos]
  have hi : |angle m a| ≤ Real.pi / 2 := by
    rw [mag,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [mul_le_mul_of_nonneg_left u Real.pi_pos.le]
  rw [white,ite_eq_right live.ne',hx.1,wave,bright_angle lo hi] at dark
  contradiction

theorem dark_step {x : PairState} {m : ℕ} {a b : ℤ} {w : Fin 3}
    (live : 2 ≤ x.pairs) (ha : x.Centered (m+w.val) a) (hb : (x.advance w).Centered m b)
    (da : x.white = false) (db : (x.advance w).white = false) : 4*b = a := by
  have h := phase_step x live w
  rw [ha.1,hb.1,wave_pow,wave_four] at h
  exact black_successor (by omega : w.val ≤ 2)
    (small_of_dark ha (by omega) da) (small_of_dark hb (by simp [advance];omega) db)
    (wave_congr h.symm)


theorem centered_exists {x : PairState} {m : ℕ} (h : x.phase^(3^m) = 1) :
    ∃ a : ℤ, x.Centered m a := by
  have nz : x.phase ≠ 0 := by
    intro e
    rw [e,zero_pow (by positivity)] at h
    exact zero_ne_one h
  have e : Complex.exp ((↑(3^m : ℕ) : ℂ) * Complex.log x.phase) = 1 := by
    rw [Complex.exp_nat_mul,Complex.exp_log nz,h]
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp e
  let a := (-n).bmod (3^m)
  refine ⟨a,?_,?_⟩
  · have hh : Complex.log x.phase = n * (2 * (Real.pi:ℂ) * Complex.I) / 3^m := by
      rw [eq_div_iff (by norm_num),mul_comm]
      push_cast at hn
      exact hn
    unfold wave
    conv_lhs => rw [← Complex.exp_log nz]
    refine Complex.exp_eq_exp_iff_exists_int.mpr ⟨-((-n).bdiv (3^m)),?_⟩
    rw [hh]
    unfold a angle
    rw [Int.bmod_eq_self_sub_mul_bdiv]
    push_cast
    field_simp
    ring
  · have l := Int.le_bmod (x := -n) (by positivity : 0 < 3^m)
    have r := Int.bmod_le (x := -n) (by positivity : 0 < 3^m)
    unfold a
    push_cast at l r
    rw [abs_eq_max_neg]
    omega

#print axioms dark_step
#print axioms centered_exists
end PairState
end
end RelaxedCollatz.Hole35Light.Sparse.Coin
