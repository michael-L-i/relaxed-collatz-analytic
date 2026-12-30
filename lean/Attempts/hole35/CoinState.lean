import Attempts.hole35.CoinPoly

/-! The charge process instantiated on the actual finite polynomial.
Remaining pairs are part of the state, so a zero-bit transition is harmless. -/
namespace RelaxedCollatz.Hole35Light.Sparse.Coin
open Finset
noncomputable section

structure PairState where
  pairs : ℕ
  z : ℂ
  unit : ‖z‖ = 1

namespace PairState

def advance (x : PairState) (w : Fin 3) : PairState :=
  ⟨x.pairs-1,x.z^(3^w.val),by rw [norm_pow,x.unit,one_pow]⟩

def phase (x : PairState) : ℂ := x.z^(2^(2*(x.pairs-1)))

def white (x : PairState) : Bool :=
  if x.pairs = 0 then false else bright x.phase

def value (x : PairState) := ‖poly (2*x.pairs) x.z‖

theorem phase_step (x : PairState) (h : 2 ≤ x.pairs) (w : Fin 3) :
    (x.advance w).phase^4 = x.phase^(3^w.val) := by
  simp only [phase,advance,← pow_mul]
  have e : 2^(2*(x.pairs-1)) = 2^(2*(x.pairs-1-1))*4 := by
    conv_lhs => rw [show 2*(x.pairs-1) = 2*(x.pairs-1-1)+2 by omega,pow_add]
    norm_num
  rw [e]; congr 1; ring

theorem renew (x : PairState) :
    value x ≤ ∑ w, weight w * charge (white x) w * value (advance x w) := by
  rcases x with ⟨_|k,z,hz⟩
  · simp [white,value,advance,poly]
    norm_num [Fin.sum_univ_succ,weight,charge]
  · simp only [value,advance,white,phase,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,
      Nat.mul_succ]
    exact pair_charge (2*k) hz

end PairState
end
end RelaxedCollatz.Hole35Light.Sparse.Coin
