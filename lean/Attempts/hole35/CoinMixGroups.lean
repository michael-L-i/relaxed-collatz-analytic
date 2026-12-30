import Attempts.hole35.CoinMixStep
import Attempts.hole35.CoinBins
import Attempts.hole35.CoinPoly
import Attempts.hole35.MixGroups

/-! Character factorization of a fixed coin weight. -/
namespace RelaxedCollatz.Hole35Light.Sparse.Coin
open Finset Mix
noncomputable section

theorem poly_sum (d : ℕ) (z : ℂ) : poly d z = (∑ w ∈ words d, z^num w) / 2^d := by
  induction d generalizing z with
  | zero => simp [words,num,poly]
  | succ d ih =>
    rw [poly,ih,ih,append_sum d 1,sum_words]
    simp only [words,sum_singleton]
    have e (x : Fin 2) : (∑ u ∈ words d, z^num (u++[x])) =
        z^(2^d*x.val) * ∑ u ∈ words d, (z^(3^x.val))^num u := by
      rw [mul_sum]
      apply sum_congr rfl
      intro u hu
      rw [num_append,mem_words.mp hu,pow_add,pow_mul z (3^ones [x])]
      simp [ones,num]
    rw [e,e]
    norm_num [pow_succ (2:ℂ)]
    ring

def group (m k : ℕ) (S : Finset Word) (a : ℕ) : ℝ :=
  (∑ w ∈ S, point m w a) / 2^k

def full (m k l : ℕ) (S : Finset Word) (a : ℕ) : ℝ :=
  (∑ w ∈ S, ∑ u ∈ words l, point m (u++w) a) / 2^(l+k)

theorem group_mass (m k : ℕ) (S : Finset Word) :
    ∑ a ∈ range (3^m), group m k S a = (S.card:ℝ)/2^k := by
  unfold group
  rw [← sum_div,sum_comm]
  simp only [point_mass,sum_const,nsmul_eq_mul,mul_one]

theorem full_mass (m k l : ℕ) (S : Finset Word) :
    ∑ a ∈ range (3^m), full m k l S a = (S.card:ℝ)/2^k := by
  unfold full
  rw [← sum_div,sum_comm]
  have aux (w : Word) : ∑ a ∈ range (3^m), ∑ u ∈ words l, point m (u++w) a =
      (2:ℝ)^l := by rw [sum_comm]; simp [point_mass,card_words]
  simp only [aux,sum_const,nsmul_eq_mul,pow_add]
  field_simp

theorem ft_point (m : ℕ) (w : Word) {z : ℂ} (hz : z^(3^m) = 1) :
    ft (3^m) (point m w) (z^(2^w.length)) = z^num w := by
  obtain ⟨a,ha,hd,hu⟩ := one_bin w m
  unfold ft
  rw [sum_eq_single_of_mem a ha]
  · simp only [point,ite_eq_left hd,Complex.ofReal_one,one_mul]
    have e (i : ℕ) : z^i = z^(i % 3^m) := by
      conv_lhs => rw [← Nat.mod_add_div i (3^m),pow_add,pow_mul,hz,one_pow,mul_one]
    rw [← pow_mul,e,show (2^w.length*a) % 3^m = num w % 3^m from hd,← e]
  · intro b hb h
    simp [point,show ¬ 2^w.length*b ≡ num w [MOD 3^m] from fun g => h (hu b hb g)]

theorem ft_div (N : ℕ) (f : ℕ → ℝ) (ξ : ℂ) (k : ℕ) :
    ft N (fun a => f a / 2^k) ξ = ft N f ξ / 2^k := by
  unfold ft
  rw [sum_div]
  apply sum_congr rfl
  intro a _
  push_cast
  ring

theorem group_ft {m k : ℕ} {S : Finset Word} (hlen : ∀ w ∈ S, w.length = k)
    {z : ℂ} (hz : z^(3^m) = 1) :
    ft (3^m) (group m k S) (z^(2^k)) = (∑ w ∈ S, z^num w) / 2^k := by
  unfold group
  rw [ft_div,ft_sum]
  congr 1
  apply sum_congr rfl
  intro w hw
  rw [← hlen w hw]
  exact ft_point m w hz

theorem factor {m k l s : ℕ} {S : Finset Word}
    (hlen : ∀ w ∈ S, w.length = k) (hones : ∀ w ∈ S, ones w = s)
    {z : ℂ} (hz : z^(3^m) = 1) :
    ft (3^m) (full m k l S) (z^(2^(l+k))) =
    poly l (z^(3^s)) * ft (3^m) (group m k S) (z^(2^(l+k))) := by
  have hz' : (z^(2^l))^(3^m) = 1 := by rw [← pow_mul,mul_comm,pow_mul,hz,one_pow]
  have t := group_ft hlen hz'
  rw [← pow_mul,← pow_add] at t
  unfold full
  rw [ft_div,ft_sum,t,poly_sum]
  have inner (w : Word) (hw : w ∈ S) :
      ft (3^m) (fun a => ∑ u ∈ words l, point m (u++w) a) (z^(2^(l+k))) =
      (∑ u ∈ words l, (z^(3^s))^num u) * (z^(2^l))^num w := by
    rw [ft_sum,sum_mul]
    apply sum_congr rfl
    intro u hu
    have e := ft_point m (u++w) hz
    rw [List.length_append,mem_words.mp hu,hlen w hw,num_append,mem_words.mp hu,hones w hw,pow_add z,
      pow_mul z,pow_mul z] at e
    exact e.trans (mul_comm _ _)
  rw [sum_congr rfl inner,← mul_sum,pow_add (2:ℂ)]
  ring

#print axioms factor
end
end RelaxedCollatz.Hole35Light.Sparse.Coin
