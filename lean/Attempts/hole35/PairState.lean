import Attempts.hole35.PairPolynomial

/-! The charge process instantiated on the actual finite polynomial.
Remaining pairs are part of the state, so a zero-bit transition is harmless. -/
namespace RelaxedCollatz.Hole35Light.ReverseFourier
open Finset ReverseWord ReverseWord.Selected
noncomputable section

structure PairState where
  pairs : ℕ
  z : ℂ
  unit : ‖z‖ = 1

namespace PairState

def advance (x : PairState) (w : Fin 5) : PairState :=
  ⟨x.pairs-1,x.z^(2^w.val),by rw [norm_pow,x.unit,one_pow]⟩

def phase (x : PairState) : ℂ := x.z^(3^(2*(x.pairs-1)))

def white (x : PairState) : Bool :=
  if x.pairs = 0 then false else bright x.phase

def value (x : PairState) := ‖poly (2*x.pairs) x.z‖

theorem phase_step (x : PairState) (h : 2 ≤ x.pairs) (w : Fin 5) :
    (x.advance w).phase^9 = x.phase^(2^w.val) := by
  simp only [phase,advance,← pow_mul]
  have e : 3^(2*(x.pairs-1)) = 3^(2*(x.pairs-1-1))*9 := by
    conv_lhs => rw [show 2*(x.pairs-1) = 2*(x.pairs-1-1)+2 by omega,pow_add]
    norm_num
  rw [e]; congr 1; ring

theorem renew (x : PairState) :
    value x ≤ ∑ w, weight w * charge (white x) w * value (advance x w) := by
  rcases x with ⟨_|k,z,hz⟩
  · simp [white,value,advance,poly,allWords,num]
    norm_num [Fin.sum_univ_succ,weight,charge]
  · simp only [value,advance,white,phase,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,
      Nat.mul_succ]
    exact pair_charge (2*k) hz

theorem finite_cancel (x : PairState) (h k : ℕ) :
    value x ≤ ratio^k + miss white advance (fun _ => true) h k x := by
  have bound (y : PairState) : value y ≤ 1 := poly_norm _ y.unit
  have empty (n : ℕ) (y : PairState) : lost advance (fun _ => true) n y = 0 := by
    induction n generalizing y with
    | zero => simp [lost]
    | succ n ih => simp [lost,ih]
  have g := horizon_bound white advance value renew (fun _ => true)
    (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 1)
    (fun y _ => bound y) bound h k x
  simpa only [one_mul,empty,add_zero] using g

#print axioms phase_step
#print axioms finite_cancel
end PairState

/-- Each word contributes to exactly one residue modulo the requested precision. -/
theorem one_bin (w : Word) (m : ℕ) :
    ∃ a ∈ range (2^m), 2^m ∣ 3^w.length * a + num w ∧
      ∀ b ∈ range (2^m), 2^m ∣ 3^w.length * b + num w → b = a := by
  let M := 2^m
  let f := fun a => (3^w.length * a + num w) % M
  have inj : Set.InjOn f ↑(range M) := by
    intro a ha b hb he
    have r : 3^w.length*a + num w ≡ 3^w.length*b + num w [MOD M] := he
    exact (Nat.ModEq.cancel_left_of_coprime
      (show Nat.Coprime M (3^w.length) from (by decide : Nat.Coprime 2 3).pow _ _)
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) r)).eq_of_lt_of_lt
        (mem_range.mp ha) (mem_range.mp hb)
  have g : (range M).image f = range M := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨a,_,rfl⟩ := mem_image.mp hz
      exact mem_range.mpr (Nat.mod_lt _ (by unfold M; positivity))
    · rw [card_image_of_injOn inj]
  obtain ⟨a,ha,e⟩ := mem_image.mp (show 0 ∈ (range M).image f by
    rw [g,mem_range]; unfold M; positivity)
  exact ⟨a,ha,Nat.dvd_of_mod_eq_zero e,fun b hb h =>
    inj hb ha (Eq.trans (Nat.mod_eq_zero_of_dvd h) e.symm)⟩

def transform (d m : ℕ) (ξ : ℂ) : ℂ :=
  ∑ a ∈ range (2^m), (law allWords id d m a : ℂ) * ξ^a

theorem transform_eq (d m : ℕ) {z : ℂ} (hz : z^(2^m) = 1) :
    transform d m ((z^(3^d))⁻¹) = poly d z := by
  classical
  have h (a : ℕ) :
      (law allWords id d m a : ℂ) * ((z^(3^d))⁻¹)^a =
      (∑ w ∈ allWords d, if 2^m ∣ 3^w.length*a + num w then
        ((z^(3^d))⁻¹)^a else 0) / 3^d := by
    unfold law hits
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    push_cast
    simp only [id_eq]
    ring
  unfold transform poly
  simp_rw [h]
  rw [← Finset.sum_div, sum_comm]
  congr 1
  apply sum_congr rfl
  intro w hw
  obtain ⟨a,ha,hd,hu⟩ := one_bin w m
  rw [sum_eq_single_of_mem a ha,ite_eq_left hd]
  · rw [all_len hw] at hd
    obtain ⟨k,hk⟩ := hd
    have e : z^(3^d*a) * z^num w = 1 := by rw [← pow_add,hk,pow_mul,hz,one_pow]
    rw [inv_pow,← pow_mul]
    exact inv_eq_of_mul_eq_one_right e
  · intro b hb hba
    exact ite_eq_right fun g => hba (hu b hb g)

#print axioms transform_eq
end
end RelaxedCollatz.Hole35Light.ReverseFourier
