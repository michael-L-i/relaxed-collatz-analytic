import Attempts.hole35.CoinTelescopeLaw

/-! Stop at the kth one. Each completed gap is an ordinary inverse exponent.
The unrevealed coins cost at most their full counting measure. -/
namespace RelaxedCollatz.Hole35Light.Sparse.Coin
open Finset Filter Topology
noncomputable section

theorem compress (w : Word) :
    ∃ (u : OWord) (j : ℕ), Valid u ∧ u.length = ones w ∧
      w.length = j + u.sum ∧ num w = 2^j * numerator u := by
  induction w with
  | nil => exact ⟨[],0,by simp [Valid,ones,num,numerator]⟩
  | cons i w ih =>
    obtain ⟨u,j,v,l,e,g⟩ := ih
    fin_cases i
    · refine ⟨u,j+1,v,?_,?_,?_⟩
      · simpa [ones] using l
      · rw [List.length_cons]; omega
      · simp [num,g,pow_succ']; ring
    · refine ⟨(j+1)::u,0,?_,?_,?_,?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|h
        · omega
        exact v a h
      · simp [ones,l]
      · rw [List.length_cons,List.sum_cons]; omega
      · simp [num,g,pow_succ',numerator,l,mul_assoc]

theorem stop (v : Word) (k : ℕ) (hk : k ≤ ones v) :
    ∃ (t w : Word) (u : OWord), v = t++w ∧ ones w = k ∧
      Valid u ∧ u.length = k ∧ w.length = u.sum ∧ num w = numerator u := by
  induction v with
  | nil =>
    simp [ones] at hk
    exact ⟨[],[],[],by simp [hk,ones,Valid,num,numerator]⟩
  | cons i v ih =>
    by_cases l : k ≤ ones v
    · obtain ⟨t,w,u,rfl,g⟩ := ih l
      exact ⟨i::t,w,u,rfl,g⟩
    rw [ones] at hk
    have e : i.val = 1 := by omega
    obtain ⟨u,j,hv,hl,he,hn⟩ := compress v
    refine ⟨[],i::v,(j+1)::u,rfl,by rw [ones]; omega,?_,?_,?_,?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|h
      · omega
      exact hv a h
    · rw [List.length_cons]; omega
    · rw [List.length_cons,List.sum_cons]; omega
    · simp [num,e,hn,pow_succ',numerator,hl,mul_assoc]

#print axioms stop

def good (d k a : ℕ) := (words d).filter fun v =>
  k ≤ ones v ∧ 2^v.length*a ≡ num v [MOD 3^k]

theorem complete {d k a : ℕ} {v : Word} (hv : v ∈ good d k a) :
    ∃ (u : OWord) (t w : Word), v = t++w ∧ ones w = k ∧ Valid u ∧ u.length = k ∧
      w.length = u.sum ∧ num w = numerator u ∧
      2^total u*a ≡ numerator u [MOD 3^k] := by
  obtain ⟨_,h,e⟩ := mem_filter.mp hv
  obtain ⟨t,w,u,rfl,l,p,q,r,s⟩ := stop v k h
  refine ⟨u,t,w,rfl,l,p,q,r,s,?_⟩
  rw [List.length_append,num_append,pow_add,mul_assoc,l,s,r] at e
  have drop : 2^t.length * numerator u + 3^k * num t ≡ 2^t.length * numerator u [MOD 3^k] := by
    simp [Nat.ModEq]
  exact Nat.ModEq.cancel_left_of_coprime
    (show Nat.Coprime (3^k) (2^t.length) from (by decide : Nat.Coprime 3 2).pow _ _)
    (e.trans drop)

theorem charge_stopped (d k a : ℕ) :
    ∃ S : Finset OWord,
      (∀ w ∈ S, w.length = k ∧ Valid w ∧ 2^total w * a ≡ numerator w [MOD 3^k]) ∧
      (3:ℝ)^k * (((good d k a).card:ℝ)/2^d) ≤ ∑ w ∈ S, (3:ℝ)^k / 2^w.sum := by
  let G := good d k a
  choose! u t w h using fun v (hv : v ∈ G) => complete hv
  let S := G.image u
  refine ⟨S,?_,?_⟩
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨_,_,p,l,_,_,g⟩ := h v hv
    exact ⟨l,p,g⟩
  have maps (v) (hv : v ∈ G) : u v ∈ S := mem_image_of_mem u hv
  have lt (v) (hv : v ∈ G) : (t v).length + (u v).sum = d := by
    have l := mem_words.mp (mem_filter.mp hv).1
    rw [(h v hv).1,List.length_append,(h v hv).2.2.2.2.1] at l
    exact l
  have eq : (3:ℝ)^k * ((G.card:ℝ)/2^d) = ∑ _v ∈ G, (3:ℝ)^k / 2^d := by
    rw [sum_const,nsmul_eq_mul]; ring
  rw [eq,← sum_fiberwise_of_maps_to maps]
  apply sum_le_sum
  intro x hx
  let F := G.filter (fun v => u v = x)
  have inj : Set.InjOn t ↑F := by
    intro v hv z hz e
    obtain ⟨p,p'⟩ := mem_filter.mp hv
    obtain ⟨q,q'⟩ := mem_filter.mp hz
    obtain ⟨ev,ov,_,_,lv,nv,_⟩ := h v p
    obtain ⟨ez,oz,_,_,lz,nz,_⟩ := h z q
    rw [p'] at lv nv
    rw [q'] at lz nz
    exact ev.trans ((congrArg₂ (· ++ ·) e
      (inject (lv.trans lz.symm) (ov.trans oz.symm) (nv.trans nz.symm))).trans ez.symm)
  have sub : F.image t ⊆ words (d-x.sum) := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    obtain ⟨p,e⟩ := mem_filter.mp hv
    have l := lt v p
    rw [e] at l
    exact mem_words.mpr (by omega)
  have c := card_le_card sub
  rw [card_image_of_injOn inj,card_words] at c
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  have le : (u v).sum ≤ d := by have := lt v hv; omega
  rw [sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right
    (show (F.card:ℝ) ≤ 2^(d-(u v).sum) by exact_mod_cast c) (by positivity))
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
    mul_right_comm,← pow_add,Nat.sub_add_cancel le,mul_comm]
#print axioms charge_stopped

theorem short_loss (d k a : ℕ) : law d k a - 2^k*(3/4:ℝ)^d ≤
    ((good d k a).card:ℝ) / 2^d := by
  have pay (v : Word) : point k v a ≤
      (if k ≤ ones v ∧ 2^v.length*a ≡ num v [MOD 3^k] then (1:ℝ) else 0) +
       2^k * (1/2:ℝ)^ones v := by
    by_cases l : k ≤ ones v
    · simp only [point,l,true_and]
      exact le_add_of_nonneg_right (by positivity)
    have e : (2:ℝ)^ones v ≤ 2^k := pow_le_pow_right₀ (by norm_num) (by omega)
    simp only [l,false_and,ite_false,zero_add,div_pow,one_pow,← mul_div_assoc,mul_one]
    apply le_trans (b := (1:ℝ))
    · unfold point; split <;> norm_num
    exact (one_le_div (by positivity)).mpr e
  have g := sum_le_sum (s := words d) fun v _ => pay v
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one,← mul_sum,ones_moment] at g
  rw [sub_le_iff_le_add,law]
  apply (div_le_div_of_nonneg_right g (by positivity : (0:ℝ) ≤ 2^d)).trans_eq
  rw [add_div,show (3/4:ℝ) = (1+1/2)/2 by norm_num,div_pow (1+1/2:ℝ) 2 d,mul_div_assoc]
  rfl

theorem finite_lower {k a : ℕ} {δ : ℝ} (h : δ < density k a) :
    ∃ S : Finset OWord,
      (∀ w ∈ S, w.length = k ∧ Valid w ∧ 2^total w * a ≡ numerator w [MOD 3^k]) ∧
      δ ≤ ∑ w ∈ S, (3:ℝ)^k / 2^w.sum := by
  have e := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
    (by norm_num)).const_mul ((2:ℝ)^k)
  have r := ((law_tendsto k a).sub e).const_mul ((3:ℝ)^k)
  rw [mul_zero,sub_zero] at r
  obtain ⟨d,hd⟩ := (r.eventually (lt_mem_nhds h)).exists
  obtain ⟨S,hs,p⟩ := charge_stopped d k a
  refine ⟨S,hs,?_⟩
  exact le_trans (le_of_lt hd)
    ((mul_le_mul_of_nonneg_left (short_loss d k a) (by positivity)).trans p)

#print axioms finite_lower
end
end RelaxedCollatz.Hole35Light.Sparse.Coin
