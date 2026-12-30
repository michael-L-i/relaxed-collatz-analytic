import Attempts.hole35.CoinRun

/-! Two explicit exponential moments absorb the finite-depth boundary
and paths consuming too many bits. -/
namespace RelaxedCollatz.Hole35Light.Sparse.Coin.PairState
open Finset
noncomputable section

private theorem miss_nonneg {S : Type} (white : S → Bool) (step : S → Fin 3 → S) (P : S → Bool) (h k : ℕ) (x : S) :
    0 ≤ miss white step P h k x := by
  induction h generalizing k x with
  | zero => rw [miss]; split <;> norm_num
  | succ h ih =>
    rw [miss]
    exact sum_nonneg fun w _ => mul_nonneg (weight_nonneg w) (ih _ _)

theorem moments_pair (E D : ℝ) :
    (∑ w : Fin 3, weight w * (E / 2^w.val + D * (4/3)^w.val)) =
      E * (9/16) + D * (49/36) := by
  norm_num [Fin.sum_univ_succ,weight]
  ring

def misses := miss white advance (fun _ => true)

def bills (h k : ℕ) (x : PairState) := chargedTail white advance h k x + misses h k x

theorem billed (h k : ℕ) (x : PairState) {B E D : ℝ}
    (hb : 0 ≤ B) (he : 0 ≤ E) (hd : 0 ≤ D)
    (last : ∀ v : List (Fin 3), v.length = h →
      (travel x v).value ≤ B + (E / 2^spent v + D * (4/3)^spent v)) :
    x.value ≤ B * bills h k x + (E * (9/16)^h + D * (49/36)^h) := by
  induction h generalizing x k E D with
  | zero =>
    have b := last [] rfl
    have t : bills 0 k x = 1 := by
      by_cases hk : k = 0 <;> simp [bills,chargedTail,misses,miss,hk]
    rw [t]
    simpa [travel,spent] using b
  | succ h ih =>
    have eq : E * (9/16)^(h+1) + D * (49/36)^(h+1) =
        ∑ w : Fin 3, weight w *
          ((E / 2^w.val) * (9/16)^h + (D * (4/3)^w.val) * (49/36)^h) := by
      rw [pow_succ,pow_succ,← mul_assoc,← mul_assoc D,← moments_pair]
      apply sum_congr rfl
      intro w _
      ring
    rw [eq,bills,chargedTail,misses,miss,← sum_add_distrib,mul_sum,← sum_add_distrib]
    apply (renew x).trans
    apply sum_le_sum
    intro w _
    let y := advance x w
    let j := k - (white x).toNat
    have bound := ih j y (E := E/2^w.val) (D := D*(4/3)^w.val)
      (by positivity) (by positivity) (by
        intro v hv
        have g := last (w::v) (by simp [hv])
        simp only [spent,List.map_cons,List.sum_cons,pow_add,travel,List.foldl_cons] at g
        unfold y travel spent
        convert g using 1
        field_simp)
    have hw := weight_nonneg w
    have hc := charge_mem (white x) w
    refine (mul_le_mul_of_nonneg_left bound (mul_nonneg hw hc.1)).trans ?_
    let M := misses h j y
    let C := chargedTail white advance h j y
    let T := E / 2^w.val * (9/16)^h + D * (4/3)^w.val * (49/36)^h
    have mt : 0 ≤ M := miss_nonneg _ _ _ _ _ _
    have tt : 0 ≤ T := by unfold T; positivity
    change weight w * charge (white x) w * (B * (C + M) + T) ≤
      B * (weight w * charge (white x) w * C + weight w * M) + weight w * T
    have u := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc.2 hw)
      (show 0 ≤ B*M + T by positivity)
    linarith only [u]

#print axioms billed

def Exact (x : PairState) (m : ℕ) : Prop :=
  x.z^(3^m) = 1 ∧ ∀ j < m, x.z^(3^j) ≠ 1

theorem travel_data (x : PairState) (v : List (Fin 3)) :
    (travel x v).pairs = x.pairs - v.length ∧ (travel x v).z = x.z^(3^spent v) ∧
    spent v ≤ 4*v.length := by
  induction v generalizing x with
  | nil => simp [travel,spent]
  | cons i v ih =>
    obtain ⟨p,e,s⟩ := ih (advance x i)
    rw [show travel x (i::v) = travel (advance x i) v from rfl,p,e]
    simp only [advance,List.length_cons,spent,List.map_cons,List.sum_cons,pow_add,← pow_mul]
    unfold spent at s
    exact ⟨by omega,trivial,by omega⟩

theorem exact_travel {x : PairState} {m : ℕ} (hx : x.Exact m)
    (v : List (Fin 3)) (le : spent v ≤ m) : (travel x v).Exact (m-spent v) := by
  unfold Exact
  rw [(travel_data x v).2.1]
  constructor
  · rw [← pow_mul,← pow_add,Nat.add_sub_of_le le,hx.1]
  · intro j hj
    rw [← pow_mul,← pow_add]
    exact hx.2 _ (by omega)

theorem phase_ne {x : PairState} {m : ℕ} (hx : x.Exact m) (hm : 0 < m) :
    x.phase ≠ 1 := by
  intro e
  let a := 2^(2*(x.pairs-1))
  obtain ⟨b,_,hb⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    (show Nat.Coprime a (3^m) from (by decide : Nat.Coprime 2 3).pow _ _)
    (Nat.one_lt_pow hm.ne' (by decide))
  have g : x.z^(a*b) = x.z := by
    conv_lhs => rw [← Nat.mod_add_div (a*b) (3^m),pow_add,pow_mul,hx.1,one_pow,mul_one,hb,pow_one]
  rw [pow_mul,show x.z^a = 1 from e,one_pow] at g
  exact hx.2 0 hm (by simp [← g])

#print axioms exact_travel
#print axioms phase_ne
end
end RelaxedCollatz.Hole35Light.Sparse.Coin.PairState
