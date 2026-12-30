import Attempts.hole35.Retain

/-! Uniform controls on all earlier cuts of a retained word. -/
namespace RelaxedCollatz.Hole35Light.ReverseWord.Selected.Retain
open Finset Filter

theorem split {j : ℕ} {v : Word} (hv : v ∈ Γ (j+1)) :
    ∃ u w : Word, v = u ++ w ∧ u.length = b j ∧ ok j u ∧ w ∈ Γ j := by
  rw [Γ,mem_image] at hv
  obtain ⟨⟨u,w⟩,h,rfl⟩ := hv
  rw [mem_product,accepted,mem_filter] at h
  exact ⟨u,w,rfl,all_len h.1.1,h.1.2,h.2⟩

theorem join_bits (u w : Word) : bits (u++w) = bits w + bits u := by
  induction u <;> simp_all [bits,add_assoc]

theorem depth (j : ℕ) : d j = 32*j*(j+1) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [d,ih,b]; ring

theorem costs {j : ℕ} {v : Word} (hv : v ∈ Γ j) :
    d j ≤ 2*bits v ∧ 2*bits v ≤ 3*d j := by
  induction j generalizing v with
  | zero => simp [Γ] at hv; simp [hv,bits,d]
  | succ j ih =>
    obtain ⟨u,w,rfl,_,⟨l,h⟩,hw⟩ := split hv
    have := ih hw
    rw [join_bits,d,b]
    omega

theorem growth {j : ℕ} {v : Word} (hv : v ∈ Γ j) :
    ∀ a t : Word, v = a ++ t → t.length + 1 ≤ 65*(bits t + 1) := by
  induction j generalizing v with
  | zero =>
    simp [Γ] at hv
    intro a t e
    simp [hv] at e
    norm_num [e.2,bits]
  | succ j ih =>
    obtain ⟨u,w,rfl,lu,_,hw⟩ := split hv
    intro a t e
    rcases List.append_eq_append_iff.mp e with ⟨c,_,rfl⟩ | ⟨c,_,rfl⟩
    · exact ih hw c t rfl
    · have low := (costs hw).1
      have lt := congrArg List.length e
      simp only [List.length_append,length hw,lu,b] at lt
      rw [join_bits,List.length_append,length hw]
      have dj : 32*j ≤ d j := by rw [depth]; nlinarith
      omega

theorem contraction {j : ℕ} {v : Word} (hv : v ∈ Γ j) :
    2^(bits v+j^2) ≤ 3^d j := by
  induction j generalizing v with
  | zero => simp [Γ] at hv; simp [hv,bits,d]
  | succ j ih =>
    obtain ⟨u,w,rfl,_,⟨_,h⟩,hw⟩ := split hv
    have r : 2^(98*(j+1)) ≤ 3^b j := by
      rw [b,add_comm 1 j,pow_mul,pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    rw [join_bits,d,pow_add (3:ℕ)]
    apply le_trans _ (Nat.mul_le_mul r (ih hw))
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith
#print axioms contraction
#print axioms growth

theorem crude (v : Word) : num v ≤ 2^(2*v.length) ∧ bits v ≤ 2*v.length := by
  induction v with
  | nil => simp [num,bits]
  | cons i v ih =>
    rw [List.length_cons,num,bits,mul_add,mul_one,pow_add]
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) ih.2
    have o : offset i ≤ 1 := by unfold offset; split <;> decide
    have a := Nat.mul_le_mul h o
    constructor <;> omega

theorem offset_step {j : ℕ} {u w : Word} (hj : 130 ≤ j)
    (lu : u.length = b j) (hw : w ∈ Γ j) :
    2^(bits w) * num u * 2^(j+1) ≤ 3^d (j+1) := by
  have p : 2*u.length+(j+1) ≤ j^2 := by rw [lu,b]; nlinarith
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (crude u).1))
  rw [← pow_add,← pow_add,add_assoc]
  apply le_trans (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left p _))
  exact (contraction hw).trans (Nat.pow_le_pow_right (by decide) (by rw [d]; omega))

theorem offset_uniform (J : ℕ) (hJ : 130 ≤ J) :
    ∃ B : ℕ, ∀ j ≥ J, ∀ v ∈ Γ j, num v ≤ 3^d j * B := by
  let B := 2^(2*d J)+1
  have aux : ∀ j ≥ J, ∀ v ∈ Γ j, num v * 2^j + 3^d j ≤ 3^d j * B * 2^j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro v hv
      have c := (crude v).1
      rw [length hv] at c
      unfold B
      rw [mul_add,mul_one,add_mul]
      apply Nat.add_le_add
      · exact Nat.mul_le_mul_right _ (c.trans (Nat.le_mul_of_pos_left _ (by positivity)))
      · exact Nat.le_mul_of_pos_right _ (by positivity)
    | succ j hj ih =>
      intro v hv
      obtain ⟨u,w,rfl,lu,_,hw⟩ := split hv
      have s := offset_step (hJ.trans hj) lu hw
      have r := Nat.mul_le_mul_left (2*3^b j) (ih w hw)
      rw [num_append,lu,d,pow_add (3:ℕ),pow_succ (2:ℕ) j]
      rw [d,pow_add (3:ℕ),pow_succ (2:ℕ) j] at s
      linarith only [r,s]
  refine ⟨B,fun j hj v hv => ?_⟩
  exact Nat.le_of_mul_le_mul_right ((Nat.le_add_right _ _).trans (aux j hj v hv)) (by positivity)

#print axioms offset_uniform

theorem cut {B : ℕ} (hb : ∀ j ≥ 130, ∀ v ∈ Γ j, num v ≤ 3^d j * B)
    (N : ℕ) (_ : 0 < N) : ∀ᶠ j in atTop, ∀ v ∈ Γ j, CutBounds B 65 N v := by
  filter_upwards [eventually_ge_atTop 130,eventually_ge_atTop N] with j hj hn
  intro v hv
  apply cut_of_growth _ _ (growth hv)
  · have h := (costs hv).1
    rw [depth] at h
    nlinarith
  · rw [length hv]
    exact hb j hj v hv

def q (j : ℕ) := 2*d j+b j

theorem precision (j : ℕ) (w : Word) (hw : w ∈ Γ j) : bits w + b j ≤ q j := by
  have := (costs hw).2
  unfold q
  omega

theorem sharp {j : ℕ} {w : Word} (hw : w ∈ Γ j) :
    slope (d j) (bits w) ≤ 1 / (2:ℝ)^(j^2) := by
  unfold slope
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact_mod_cast contraction hw

theorem window {j : ℕ} (hj : 200 ≤ j) :
    1 / (2:ℝ)^(j^2) * 2^(2*b j + b (j+1)) ≤ 1 := by
  rw [one_div,inv_mul_le_iff₀ (by positivity),mul_one]
  exact pow_le_pow_right₀ (by norm_num) (by unfold b; nlinarith)

#print axioms cut
end RelaxedCollatz.Hole35Light.ReverseWord.Selected.Retain
