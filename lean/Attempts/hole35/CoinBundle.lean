import Attempts.hole35.CoinPush

/-! Composition on a ternary grid with signed intermediate states. -/
namespace RelaxedCollatz.Hole35Light.Sparse.Coin
open Finset
noncomputable section

theorem raw_dvd_iff {w : Word} {m z : ℕ} :
    (3:ℤ)^m ∣ raw w z ↔ 2^w.length*z ≡ num w [MOD 3^m] := by
  rw [← Int.natCast_modEq_iff,Int.modEq_iff_dvd]
  push_cast
  exact dvd_sub_comm

theorem raw_append (u w : Word) (z : ℤ) :
    raw (u++w) z = 2^u.length * raw w z - 3^ones w * num u := by
  rw [raw,raw,num_append,List.length_append,pow_add]
  push_cast
  ring

theorem raw_truncate {u w : Word} {z : ℕ}
    (h : (3:ℤ)^ones w ∣ raw (u++w) z) : (3:ℤ)^ones w ∣ raw w z := by
  rw [raw_dvd_iff] at h ⊢
  rw [num_append,List.length_append,pow_add,mul_assoc] at h
  have e : 2^u.length * num w + 3^ones w * num u ≡ 2^u.length * num w [MOD 3^ones w] := by
    simp [Nat.ModEq]
  exact Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 2).pow _ _) (h.trans e)

theorem push_append (u w : Word) {b q : ℕ} (h : ℕ → ℝ) (le : ones u + b ≤ q) (z : ℕ) :
    push (u++w) b h z = push w q (push u b h) z := by
  by_cases hd : (3:ℤ)^ones w ∣ raw w z
  · obtain ⟨y,hy⟩ := hd
    have eq : raw (u++w) z = 3^ones w * raw u y := by
      rw [raw_append,hy,raw]; ring
    rw [push,push,pushZ,pushZ,eq,hy,ite_eq_left (dvd_mul_right _ _),
      Int.mul_ediv_cancel_left _ (by positivity), push, pushZ_period h le (residue_mod q y),
      ones_append,pow_add,← Int.ediv_ediv_of_nonneg (by positivity),
      Int.mul_ediv_cancel_left _ (by positivity),pushZ]
    simp only [Int.mul_dvd_mul_iff_left (by positivity : (3:ℤ)^ones w ≠ 0)]
    split
    · rw [List.length_append,scale,scale,scale,pow_add,pow_add]; ring
    · simp
  have hn : ¬ (3:ℤ)^ones (u++w) ∣ raw (u++w) z :=
    fun t => hd (raw_truncate (dvd_trans (pow_dvd_pow 3 (by rw [ones_append]; omega)) t))
  simp only [push,pushZ,ite_eq_right hd,ite_eq_right hn]

#print axioms push_append

theorem bundle_append {A S : Finset Word} {a b : ℕ} (ha : ∀ u ∈ A, u.length = a)
    (h : ℕ → ℝ) (z : ℕ) :
    bundle ((A ×ˢ S).image (fun p => p.1 ++ p.2)) b h z =
      bundle S (a+b) (bundle A b h) z := by
  unfold bundle
  rw [sum_image, sum_product, sum_comm]
  · apply sum_congr rfl
    intro w _
    rw [show ∑ u ∈ A, push (u++w) b h z =
        ∑ u ∈ A, push w (a+b) (push u b h) z from sum_congr rfl fun u hu =>
          push_append _ _ _ (by rw [← ha u hu]; exact Nat.add_le_add_right (ones_le _) _) _]
    unfold push pushZ
    by_cases hd : (3:ℤ)^ones w ∣ raw w z <;> simp only [hd,ite_true,ite_false,mul_sum,sum_const_zero]
  · rintro ⟨v,w⟩ hv ⟨v',w'⟩ hv' e
    exact Prod.ext_iff.mpr (List.append_inj e
      ((ha v (mem_product.mp hv).1).trans (ha v' (mem_product.mp hv').1).symm))

theorem bundle_period {A : Finset Word} {a b : ℕ} (ha : ∀ u ∈ A, u.length = a)
    (h : ℕ → ℝ) {x y : ℕ} (e : x ≡ y [MOD 3^(a+b)]) : bundle A b h x = bundle A b h y := by
  apply sum_congr rfl
  intro w hw
  exact push_period h (by have := ones_le w; rw [ha w hw] at this; omega) e

theorem push_lift {w : Word} {h : ℕ → ℝ} {b q : ℕ}
    (per : ∀ x y, x ≡ y [MOD 3^b] → h x = h y)
    (le : b ≤ q) (z : ℕ) : push w b h z = push w q h z := by
  unfold push pushZ
  split
  · congr 1
    apply per
    rw [← Int.natCast_modEq_iff]
    push_cast
    exact (residue_mod b _).trans ((residue_mod q _).symm.of_dvd (pow_dvd_pow 3 le))
  · rfl

theorem bundle_lift (S : Finset Word) {h : ℕ → ℝ} {b q : ℕ}
    (per : ∀ x y, x ≡ y [MOD 3^b] → h x = h y)
    (le : b ≤ q) (z : ℕ) : bundle S b h z = bundle S q h z :=
  sum_congr rfl fun _ _ => push_lift per le z

theorem bundle_sub (S : Finset Word) (q : ℕ) (f g : ℕ → ℝ) (z : ℕ) :
    bundle S q f z - bundle S q g z = bundle S q (fun x => f x - g x) z := by
  unfold bundle
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  unfold push pushZ
  split <;> ring

theorem bundle_smooth {S : Finset Word} {d : ℕ} {B Ω : ℝ}
    (hB : 0 ≤ B) (hΩ : 0 ≤ Ω)
    (len : ∀ w ∈ S, w.length = d)
    (bound : ∀ w ∈ S, (num w : ℝ) ≤ 2^d*B)
    (hs : ∀ w ∈ S, scale (ones w) d ≤ Ω)
    (q : ℕ) (h : ℕ → ℝ) (z : ℕ) :
    |bundle S q h z| ≤ (d+1:ℝ)*((B + Ω * 3^q) * ((∑ a ∈ range (3^q), |h a|)/3^q)) := by
  let T := S.filter (fun w => (3:ℤ)^ones w ∣ raw w z)
  let y := fun w => raw w z / (3:ℤ)^ones w
  have eq : bundle S q h z = ∑ w ∈ T, scale (ones w) d * h (residue (3^q) (y w)) := by
    unfold bundle T
    rw [sum_filter]
    apply sum_congr rfl
    intro w hw
    unfold push pushZ y
    rw [len w hw]
  have t := smoothing (S := T) (C := range (d+1)) (z := z) (d := d) (Q := 3^q)
    hB hΩ (by positivity) y (by
      intro w hw
      obtain ⟨hw,hd⟩ := mem_filter.mp hw
      refine ⟨len w hw,mem_range.mpr ?_,bound w hw,?_,hs w hw⟩
      · have := ones_le w
        rw [len w hw] at this
        omega
      · change (2:ℤ)^d*z = (3:ℤ)^ones w * (raw w z / 3^ones w) + num w
        rw [Int.mul_ediv_cancel' hd,raw,len w hw,sub_add_cancel]) h
  rw [eq]
  simpa only [card_range,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] using t

#print axioms bundle_append
#print axioms bundle_smooth
end
end RelaxedCollatz.Hole35Light.Sparse.Coin
