import Attempts.hole35.CoinSmear

/-! Weighted ternary tables of coin strings. -/
namespace RelaxedCollatz.Hole35Light.Sparse.Coin
open Finset
noncomputable section

def raw (w : Word) (z : ℤ) := (2:ℤ)^w.length*z - num w

def pushZ (w : Word) (b : ℕ) (h : ℕ → ℝ) (z : ℤ) : ℝ :=
  if (3:ℤ)^ones w ∣ raw w z then
    scale (ones w) w.length * h (residue (3^b) (raw w z / 3^ones w))
  else 0

def push (w : Word) (b : ℕ) (h : ℕ → ℝ) (z : ℕ) := pushZ w b h z

def bundle (S : Finset Word) (b : ℕ) (h : ℕ → ℝ) (z : ℕ) :=
  ∑ w ∈ S, push w b h z



theorem residue_pow (q : ℕ) (x : ℤ) : (residue (3^q) x : ℤ) = x % (3:ℤ)^q := by
  unfold residue
  push_cast
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

theorem residue_mod (q : ℕ) (x : ℤ) : (residue (3^q) x : ℤ) ≡ x [ZMOD 3^q] := by
  rw [residue_pow]
  simp [Int.ModEq]

theorem pushZ_period {w : Word} {b q : ℕ} (h : ℕ → ℝ) (le : ones w + b ≤ q)
    {x y : ℤ} (e : x ≡ y [ZMOD 3^q]) : pushZ w b h x = pushZ w b h y := by
  have er : raw w x ≡ raw w y [ZMOD (3:ℤ)^(ones w + b)] :=
    ((e.mul_left ((2:ℤ)^w.length)).sub_right (num w)).of_dvd (pow_dvd_pow 3 le)
  rw [pow_add] at er
  have dvd := (er.of_dvd (dvd_mul_right _ _)).dvd_iff
  unfold pushZ
  by_cases hx : (3:ℤ)^ones w ∣ raw w x
  · have hy := dvd.mp hx
    rw [ite_eq_left hx,ite_eq_left hy]
    have eq : raw w x / (3:ℤ)^ones w ≡ raw w y / (3:ℤ)^ones w [ZMOD 3^b] := by
      rw [Int.modEq_iff_dvd, ← Int.mul_dvd_mul_iff_left (by positivity : (3:ℤ)^ones w ≠ 0),
        mul_sub,Int.mul_ediv_cancel' hx,Int.mul_ediv_cancel' hy]
      exact Int.modEq_iff_dvd.mp er
    congr 2
    exact Int.ofNat_inj.mp (by rw [residue_pow,residue_pow]; exact eq.eq)
  · rw [ite_eq_right hx,ite_eq_right (mt dvd.mpr hx)]

theorem push_period {w : Word} {b q : ℕ} (h : ℕ → ℝ) (le : ones w + b ≤ q)
    {x y : ℕ} (e : x ≡ y [MOD 3^q]) : push w b h x = push w b h y := by
  exact pushZ_period h le (by exact_mod_cast Int.natCast_modEq_iff.mpr e)

#print axioms push_period
end
end RelaxedCollatz.Hole35Light.Sparse.Coin
