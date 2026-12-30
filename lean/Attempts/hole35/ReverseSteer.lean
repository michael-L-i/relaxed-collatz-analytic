import Attempts.hole35.ReverseWords

/-! Steering in C-R72 §6. Squaring an affine jump lifts one binary place. -/
namespace RelaxedCollatz.Hole35Light.ReverseWord

theorem chain {x y z : ℕ} (h : ReverseAncestor x y) (g : ReverseAncestor y z) :
    ReverseAncestor x z := by
  obtain ⟨n,rfl⟩ := h
  obtain ⟨m,rfl⟩ := g
  exact ⟨n+m, Function.iterate_add_apply ..⟩

theorem up (x : ℕ) : ReverseAncestor x (3*x+1) := by
  use 1
  simp only [Function.iterate_one, reverseMap]
  split_ifs <;> omega

theorem halfUp {x : ℕ} (hx : x%2 = 1) : ReverseAncestor x ((3*x+1)/2) := by
  use 1
  simp only [Function.iterate_one, reverseMap]
  split_ifs <;> omega

theorem oddUp (x : ℕ) : ∃ z, ReverseAncestor x z ∧ z%2 = 1 := by
  by_cases h : x%2 = 1
  · exact ⟨x, ⟨0,rfl⟩, h⟩
  exact ⟨_, up x, by omega⟩

theorem aperiodicUp (x : ℕ) : ∃ z, ReverseAncestor x z ∧ Nonperiodic z := by
  obtain ⟨y,hy,ho⟩ := oddUp x
  by_cases h : Nonperiodic (3*y+1)
  · exact ⟨_, chain hy (up y), h⟩
  refine ⟨_, chain hy (halfUp ho), ?_⟩
  unfold Nonperiodic at h ⊢
  push Not at h
  obtain ⟨n,hn,en⟩ := h
  intro m hm em
  have a : Function.IsPeriodicPt reverseMap n (3*y+1) := en
  have b : Function.IsPeriodicPt reverseMap m ((3*y+1)/2) := em
  have e : reverseMap^[n*m] (3*y+1) = 3*y+1 := a.mul_const m
  have f : reverseMap^[n*m] ((3*y+1)/2) = (3*y+1)/2 := by
    rw [mul_comm]; exact b.mul_const n
  have eq : reverseMap (3*y+1) = reverseMap ((3*y+1)/2) := by
    unfold reverseMap; split_ifs <;> omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show n*m ≠ 0 by positivity)
  rw [hk, Function.iterate_succ_apply, eq] at e
  rw [hk, Function.iterate_succ_apply] at f
  omega

theorem jump (q : ℕ) (hq : 2 ≤ q) :
    ∃ r : ℕ, r%2 = 1 ∧ ∀ x, ReverseAncestor x (x + 2^q * (r*(2*x+1))) := by
  induction q, hq using Nat.le_induction with
  | base =>
    refine ⟨1,rfl,fun x => ?_⟩
    convert chain (up x) (up _) using 1
    ring
  | succ q hq ih =>
    obtain ⟨r,hr,H⟩ := ih
    refine ⟨r*(1+2^q*r), ?_, fun x => ?_⟩
    · have : 2^q % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
      simp [Nat.mul_mod, Nat.add_mod, hr, this]
    · convert chain (H x) (H _) using 1
      ring

theorem modFour (x y : ℕ) : ∃ a, ReverseAncestor x a ∧ a%4 = y%4 := by
  obtain ⟨z,hz,ho⟩ := oddUp x
  have hh := chain hz (chain (up z) (up _))
  have u := chain hz (halfUp ho)
  have v := chain hh (halfUp (by omega))
  have all : ∀ i : ℕ, i < 4 → ∃ a, ReverseAncestor x a ∧ a%4 = i := by
    intro i hi
    have e : z%8 = 1 ∨ z%8 = 3 ∨ z%8 = 5 ∨ z%8 = 7 := by omega
    rcases e with e|e|e|e <;> interval_cases i <;>
      first | exact ⟨_, hz, by omega⟩ | exact ⟨_, chain hz (up _), by omega⟩
            | exact ⟨_, u, by omega⟩ | exact ⟨_, v, by omega⟩
            | exact ⟨_, chain u (up _), by omega⟩ | exact ⟨_, chain v (up _), by omega⟩
  exact all _ (Nat.mod_lt _ (by decide))

theorem flipBit {m x y r : ℕ} (hm : 0 < m) (h : x%m = y%m)
    (hr : r%2 = 1) (hne : x%(m*2) ≠ y%(m*2)) :
    (x + m*r)%(m*2) = y%(m*2) := by
  have form (z : ℕ) : z%(m*2) = z%m + m*(z/m%2) := by
    simpa only [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] using (Nat.mod_add_div (z%(m*2)) m).symm
  have reduce (k : ℕ) : (x + m*k) / m = x/m + k := Nat.add_mul_div_left _ _ hm
  rw [form,form] at hne ⊢
  rw [Nat.add_mul_mod_self_left, reduce, h]
  have alt : (x/m+r)%2 = y/m%2 := by
    by_cases eq : x/m%2 = y/m%2
    · exact False.elim (hne (by rw [eq,h]))
    omega
  rw [alt]

theorem steer (x y q : ℕ) (hq : 2 ≤ q) :
    ∃ a, ReverseAncestor x a ∧ a%2^q = y%2^q := by
  induction q, hq using Nat.le_induction with
  | base => exact modFour x y
  | succ q hq ih =>
    obtain ⟨a,ha,h⟩ := ih
    rw [pow_succ]
    by_cases e : a%(2^q*2) = y%(2^q*2)
    · exact ⟨_,ha,e⟩
    obtain ⟨r,hr,H⟩ := jump q hq
    exact ⟨_,chain ha (H a),flipBit (by positivity) h (by simp [Nat.mul_mod, Nat.add_mod, hr]) e⟩

theorem steer_nonperiodic (x y q : ℕ) (hq : 2 ≤ q) :
    ∃ a, ReverseAncestor x a ∧ Nonperiodic a ∧ 0 < a ∧ a%2^q = y%2^q := by
  obtain ⟨z,hz,hp⟩ := aperiodicUp x
  obtain ⟨a,ha,he⟩ := steer z y q hq
  have hn : Nonperiodic a := by
    obtain ⟨k,rfl⟩ := ha
    intro d hd e
    apply hp d hd
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, e]
  refine ⟨a,chain hz ha,hn,Nat.pos_of_ne_zero ?_,he⟩
  intro e
  subst a
  exact hn 1 (by decide) rfl

#print axioms steer_nonperiodic
end RelaxedCollatz.Hole35Light.ReverseWord
