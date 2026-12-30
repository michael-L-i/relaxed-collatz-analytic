import Attempts.hole35.SparseSwitch

/-! Two bounded ordinary predecessors of a unit. The shorter branch
and an even site on the longer one merge in a single ordinary step. -/

namespace RelaxedCollatz.Hole35Light.Sparse

private theorem descend_pow (k x : ℕ) : step^[k] (2 ^ k * x) = x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, Function.iterate_succ_apply]
    have even (v : ℕ) : step (2 * v) = v := by unfold step; split <;> omega
    rw [even, ih]

private theorem pair_exponents (a : ℕ) (ha : a % 3 ≠ 0) :
    ∃ e r : ℕ, e + (r+1) ≤ 6 ∧ 1 ≤ e ∧
      (2 ^ e * a % 9 = 4 ∨ 2 ^ e * a % 9 = 7) ∧
      (2 ^ (e + (r + 1)) * a % 9 = 4 ∨ 2 ^ (e + (r + 1)) * a % 9 = 7) := by
  have h : a % 9 = 1 ∨ a % 9 = 2 ∨ a % 9 = 4 ∨
      a % 9 = 5 ∨ a % 9 = 7 ∨ a % 9 = 8 := by omega
  rcases h with h|h|h|h|h|h
  · use 2, 1
    norm_num [Nat.mul_mod, h]
  · use 1, 1
    norm_num [Nat.mul_mod, h]
  · use 2, 3
    norm_num [Nat.mul_mod, h]
  · use 3, 1
    norm_num [Nat.mul_mod, h]
  · use 4, 1
    norm_num [Nat.mul_mod, h]
  · use 1, 3
    norm_num [Nat.mul_mod, h]

private theorem branch {e a : ℕ} (hle : e ≤ 6) (he : 1 ≤ e)
    (h : 2 ^ e * a % 9 = 4 ∨ 2 ^ e * a % 9 = 7) :
    ∃ b, 0 < b ∧ b % 2 = 1 ∧ b % 3 ≠ 0 ∧ b ≤ 64 * a ∧ Anc a b ∧ step b = 2 ^ e * a := by
  have hd : 2 ∣ 2 ^ e * a := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have hb : 2 ^ e * a ≤ 64 * a := Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by decide) hle)
  let b := 2 ^ e * a / 3
  have ho : b % 2 = 1 := by unfold b; omega
  have hs : step b = 2 ^ e * a := by unfold step; split <;> unfold b at * <;> omega
  refine ⟨b, by omega, ho, by unfold b; omega, by unfold b; omega, ⟨e+1, ?_⟩, hs⟩
  rw [Function.iterate_succ_apply, hs, descend_pow]

theorem seed (a : ℕ) (ha : a % 3 ≠ 0) :
    ∃ b : ℕ, 0 < b ∧ b % 2 = 1 ∧ b % 3 ≠ 0 ∧ b ≤ 64 * a ∧ Anc a b ∧
      ∀ d : ℕ, 0 < d → step^[d] b ≠ b := by
  obtain ⟨e,r,hle,he,h1,h2⟩ := pair_exponents a ha
  obtain ⟨b,bp,bo,bu,bb,ba,bs⟩ := branch (by omega) he h1
  obtain ⟨c,cp,co,cu,cb,ca,cs⟩ := branch hle (by omega) h2
  by_cases hn : ∀ n : ℕ, 0 < n → step^[n] b ≠ b
  · exact ⟨b,bp,bo,bu,bb,ba,hn⟩
  push Not at hn
  obtain ⟨n,np,nb⟩ := hn
  refine ⟨c,cp,co,cu,cb,ca,?_⟩
  intro m mp mc
  let y := 2 * (2 ^ e * a)
  have yc : step^[r+1] c = y := by
    rw [Function.iterate_succ_apply, cs, show e+(r+1) = r+(1+e) by omega,
      pow_add, mul_assoc, descend_pow, pow_add, pow_one, mul_assoc]
  have my : Function.IsPeriodicPt step m y := by
    change step^[m] y = y
    rw [← yc, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, mc]
  have nb' : Function.IsPeriodicPt step n b := nb
  have eq : step y = step b := by rw [bs]; unfold step y; split <;> omega
  have eqb : step^[n * m] b = b := nb'.mul_const m
  have eqy : step^[n * m] y = y := by rw [mul_comm]; exact my.mul_const n
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show n * m ≠ 0 by positivity)
  rw [hk, Function.iterate_succ_apply, eq] at eqy
  rw [hk, Function.iterate_succ_apply] at eqb
  unfold y at eqy
  omega

#print axioms seed
end RelaxedCollatz.Hole35Light.Sparse
