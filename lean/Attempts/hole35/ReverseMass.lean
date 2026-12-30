import Attempts.hole35.ReverseAtoms
import Attempts.hole35.SelectedAverage

/-! Explicit bounded reverse words with uniformly positive probability.
No mixing or stability assumption is used here. -/
namespace RelaxedCollatz.Hole35Light.ReverseWord.Selected
open Finset
noncomputable section

def allWords : ℕ → Finset Word
  | 0 => {[]}
  | d+1 => (univ ×ˢ allWords d).image (fun p => p.1 :: p.2)

theorem all_len {d : ℕ} {w : Word} (h : w ∈ allWords d) : w.length = d := by
  induction d generalizing w with
  | zero => simp [allWords] at h; simp [h]
  | succ d ih =>
    rw [allWords] at h
    obtain ⟨⟨i,u⟩,hu,rfl⟩ := mem_image.mp h
    exact congrArg Nat.succ (ih (mem_product.mp hu).2)

theorem branch_sum (d : ℕ) (f : Word → ℝ) :
    ∑ w ∈ allWords (d+1), f w =
      ∑ w ∈ allWords d, (f (0::w) + f (1::w) + f (2::w)) := by
  rw [allWords, sum_image]
  · rw [sum_product, sum_comm]
    apply sum_congr rfl
    intro w _
    simp [Fin.sum_univ_succ,add_assoc]
  · rintro ⟨i,u⟩ _ ⟨j,v⟩ _ h
    simpa using h

theorem all_card (d : ℕ) : ((allWords d).card:ℝ) = 3^d := by
  induction d with
  | zero => simp [allWords]
  | succ d ih =>
    have h := branch_sum d (fun _ => 1)
    simp only [sum_const,nsmul_eq_mul,mul_one] at h
    rw [h,ih,pow_succ]; ring

theorem moments (d : ℕ) :
    (∑ w ∈ allWords d, (2:ℝ)^bits w) = 7^d ∧
    (∑ w ∈ allWords d, (1/2:ℝ)^bits w) = (7/4:ℝ)^d ∧
    (∑ w ∈ allWords d, (num w:ℝ)) + 7^d = 9^d := by
  induction d with
  | zero => simp [allWords,bits,num]
  | succ d ih =>
    obtain ⟨u,v,t⟩ := ih
    rw [branch_sum,branch_sum,branch_sum]
    norm_num [bits,offset,num,pow_add,sum_add_distrib,← mul_sum,← sum_mul,u,v]
    ring_nf
    simp only [true_and]
    linarith only [t]

def bounded (j : ℕ) := (allWords (4*j)).filter
  (fun w => j ≤ bits w ∧ num w ≤ 3^(4*j)*4)

theorem small_bits {j : ℕ} (hj : 0 < j) :
    (2:ℝ)^j * (7/4:ℝ)^(4*j) ≤ 3^(4*j)/4 := by
  rw [pow_mul,pow_mul,← mul_pow]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [pow_succ,pow_succ ((3:ℝ)^4),mul_div_assoc]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    (by norm_num) (by positivity) (by positivity)

theorem bounded_mass (j : ℕ) (hj : 0 < j) :
    (1/2:ℝ) ≤ ((bounded j).card:ℝ) / 3^(4*j) := by
  let d := 4*j
  let good := fun w : Word => j ≤ bits w ∧ num w ≤ 3^d*4
  have pay (w : Word) : (1:ℝ) ≤ (if good w then (1:ℝ) else 0) +
      2^j * (1/2:ℝ)^bits w + (num w:ℝ) / (3^d*4) := by
    split
    · exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
    · rename_i hn
      unfold good at hn
      by_cases h : j ≤ bits w
      · have big : (3:ℝ)^d*4 ≤ num w := by exact_mod_cast le_of_not_ge (fun e => hn ⟨h,e⟩)
        exact le_add_of_nonneg_of_le (by positivity)
          ((one_le_div (by positivity)).mpr big)
      · have q : (1:ℝ) ≤ 2^j * (1/2:ℝ)^bits w := by
          rw [div_pow,one_pow,← mul_div_assoc,mul_one,one_le_div (by positivity)]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        rw [zero_add]
        exact le_add_of_le_of_nonneg q (by positivity)
  have h := sum_le_sum (s := allWords d) fun w _ => pay w
  rw [sum_const,nsmul_eq_mul,mul_one,all_card,sum_add_distrib,sum_add_distrib,
    ← sum_filter,sum_const,nsmul_eq_mul,mul_one,← mul_sum,← sum_div,(moments d).2.1] at h
  have u : (∑ w ∈ allWords d, (num w:ℝ)) / (3^d*4) ≤ 3^d / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have r : (9:ℝ)^d = 3^d*3^d := by rw [← mul_pow]; norm_num
    linarith only [(moments d).2.2,r,show (0:ℝ) ≤ 7^d by positivity]
  change (1/2:ℝ) ≤ (((allWords d).filter good).card:ℝ) / 3^d
  rw [le_div_iff₀ (by positivity)]
  have t : (2:ℝ)^j * (7/4:ℝ)^d ≤ 3^d/4 := small_bits hj
  linarith only [h,u,t]

theorem bounded_words (j : ℕ) (v : Word) (hv : v ∈ bounded j) :
    v.length = 4*j ∧ CutBounds 4 4 j v := by
  obtain ⟨mem,hb,hnum⟩ := mem_filter.mp hv
  have e := all_len mem
  refine ⟨e,hb,?_⟩
  intro u i w eq _ _
  rw [← e,eq] at hnum
  rw [eq,List.length_append] at e
  exact ⟨by omega,prefix_bound _ _ hnum⟩

def raw (j a : ℕ) := histogram bounded (fun i => 4*i) j a

theorem raw_peak (j : ℕ) (hj : 0 < j) : ∃ a, 1/2 ≤ raw j a :=
  hist_peak bounded (fun i => 4*i) j (bounded_mass j hj)

#print axioms bounded_mass
#print axioms bounded_words
#print axioms raw_peak
end
end RelaxedCollatz.Hole35Light.ReverseWord.Selected
