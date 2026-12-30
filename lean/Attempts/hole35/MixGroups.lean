import Attempts.hole35.MixStep

/-! Factorization of a fixed-cost prefix group. The character variable
for the numerator has already absorbed the modular power of three. -/
namespace RelaxedCollatz.Hole35Light.Mix
open Finset ReverseWord ReverseWord.Selected ReverseFourier
noncomputable section

def point (m : ℕ) (w : Word) (a : ℕ) : ℝ :=
  if 2^m ∣ 3^w.length*a + num w then 1 else 0

def group (m k : ℕ) (S : Finset Word) (a : ℕ) : ℝ :=
  (∑ w ∈ S, point m w a) / 3^k

def full (m k l : ℕ) (S : Finset Word) (a : ℕ) : ℝ :=
  (∑ w ∈ S, ∑ u ∈ allWords l, point m (u++w) a) / 3^(l+k)

theorem point_mass (m : ℕ) (w : Word) :
    ∑ a ∈ range (2^m), point m w a = 1 := by
  obtain ⟨a,ha,hd,hu⟩ := one_bin w m
  rw [sum_eq_single_of_mem a ha,point,ite_eq_left hd]
  exact fun b hb h => ite_eq_right fun g => h (hu b hb g)

theorem group_mass (m k : ℕ) (S : Finset Word) :
    ∑ a ∈ range (2^m), group m k S a = (S.card:ℝ)/3^k := by
  unfold group
  rw [← sum_div,sum_comm]
  simp only [point_mass,sum_const,nsmul_eq_mul,mul_one]

theorem full_mass (m k l : ℕ) (S : Finset Word) :
    ∑ a ∈ range (2^m), full m k l S a = (S.card:ℝ)/3^k := by
  unfold full
  rw [← sum_div,sum_comm]
  have aux (w : Word) : ∑ a ∈ range (2^m), ∑ u ∈ allWords l, point m (u++w) a =
      (3:ℝ)^l := by rw [sum_comm]; simp [point_mass,all_card]
  simp only [aux,sum_const,nsmul_eq_mul,pow_add]
  field_simp

theorem ft_point (m : ℕ) (w : Word) {z : ℂ} (hz : z^(2^m) = 1) :
    ft (2^m) (point m w) ((z^(3^w.length))⁻¹) = z^num w := by
  obtain ⟨a,ha,hd,hu⟩ := one_bin w m
  unfold ft
  rw [sum_eq_single_of_mem a ha]
  · simp only [point,ite_eq_left hd,Complex.ofReal_one,one_mul]
    obtain ⟨j,hj⟩ := hd
    have e : z^(3^w.length*a) * z^num w = 1 := by rw [← pow_add,hj,pow_mul,hz,one_pow]
    rw [inv_pow,← pow_mul]
    exact inv_eq_of_mul_eq_one_right e
  · intro b hb h
    simp [point,show ¬ 2^m ∣ 3^w.length*b + num w from fun g => h (hu b hb g)]

theorem ft_sum {α : Type} (N : ℕ) (S : Finset α) (f : α → ℕ → ℝ) (ξ : ℂ) :
    ft N (fun a => ∑ w ∈ S, f w a) ξ = ∑ w ∈ S, ft N (f w) ξ := by
  unfold ft
  simp only [Complex.ofReal_sum,sum_mul]
  rw [sum_comm]

theorem ft_div (N : ℕ) (f : ℕ → ℝ) (ξ : ℂ) (k : ℕ) :
    ft N (fun a => f a / 3^k) ξ = ft N f ξ / 3^k := by
  unfold ft
  rw [sum_div]
  apply sum_congr rfl
  intro a _
  push_cast
  ring

theorem group_ft {m k : ℕ} {S : Finset Word} (hlen : ∀ w ∈ S, w.length = k)
    {z : ℂ} (hz : z^(2^m) = 1) :
    ft (2^m) (group m k S) ((z^(3^k))⁻¹) = (∑ w ∈ S, z^num w) / 3^k := by
  unfold group
  rw [ft_div,ft_sum]
  congr 1
  apply sum_congr rfl
  intro w hw
  rw [← hlen w hw]
  exact ft_point m w hz

theorem factor {m k l s : ℕ} {S : Finset Word}
    (hlen : ∀ w ∈ S, w.length = k) (hbits : ∀ w ∈ S, bits w = s)
    {z : ℂ} (hz : z^(2^m) = 1) :
    ft (2^m) (full m k l S) ((z^(3^(l+k)))⁻¹) =
    poly l (z^(2^s)) * ft (2^m) (group m k S) ((z^(3^(l+k)))⁻¹) := by
  have hz' : (z^(3^l))^(2^m) = 1 := by rw [← pow_mul,mul_comm,pow_mul,hz,one_pow]
  have t := group_ft hlen hz'
  rw [← pow_mul,← pow_add] at t
  unfold full
  rw [ft_div,ft_sum,t,poly]
  have inner (w : Word) (hw : w ∈ S) :
      ft (2^m) (fun a => ∑ u ∈ allWords l, point m (u++w) a) ((z^(3^(l+k)))⁻¹) =
      (∑ u ∈ allWords l, (z^(2^s))^num u) * (z^(3^l))^num w := by
    rw [ft_sum,sum_mul]
    apply sum_congr rfl
    intro u hu
    have e := ft_point m (u++w) hz
    rw [List.length_append,all_len hu,hlen w hw,num_append,all_len hu,hbits w hw,pow_add z,
      pow_mul z,pow_mul z] at e
    exact e.trans (mul_comm _ _)
  rw [sum_congr rfl inner,← mul_sum,pow_add (3:ℂ)]
  ring

#print axioms factor
end
end RelaxedCollatz.Hole35Light.Mix
