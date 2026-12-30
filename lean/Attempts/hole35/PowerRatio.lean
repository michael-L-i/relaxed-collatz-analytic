import Attempts.pow3inf.Pow3Inf

/-! C-R71 §5. Alignment of binary and ternary scales via the one-sided
    Dirichlet estimate already verified for powers of three. -/

namespace RelaxedCollatz.Hole35Light.Sparse

private theorem crossing {a c u v : ℕ} (ha : 0 < a) (hac : a < c)
    (hv : 0 < v) (hu : v < u) :
    ∃ n : ℕ, a * u ^ n ≤ c * v ^ n ∧ c * v ^ (n+1) ≤ a * u ^ (n+1) := by
  have hv' : (0:ℚ) < v := by exact_mod_cast hv
  have hratio : (1:ℚ) < (u:ℚ) / v :=
    (one_lt_div hv').mpr (by exact_mod_cast hu)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (c:ℚ) hratio
  rw [div_pow, lt_div_iff₀ (by positivity)] at hm
  have hex : ∃ n : ℕ, c * v ^ n ≤ a * u ^ n := by
    have hm' : c * v ^ m < u ^ m := by exact_mod_cast hm
    exact ⟨m, hm'.le.trans (Nat.le_mul_of_pos_left _ ha)⟩
  have h := Nat.find_spec hex
  cases e : Nat.find hex with
  | zero => rw [e] at h; simp at h; omega
  | succ n =>
    refine ⟨n, (lt_of_not_ge (Nat.find_min hex (show n < Nat.find hex by omega))).le, ?_⟩
    rwa [e] at h

/-- The two intervals of §5 intersect. In fact the initial point of the
    binary interval already lies in the ternary interval. -/
theorem align (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∃ i j : ℕ, 4 * (a*2^i) ≤ (4*b+1)*3^j ∧ 4 * (b*3^j) ≤ (4*a+1)*2^i := by
  obtain ⟨u,v,hlt,hsmall⟩ := Pow3Inf.exists_good_pair (4*b)
  have hsize : 4*b ≤ 2*3^(4*b) :=
    (Nat.lt_pow_self (by decide : 1 < 3)).le.trans (Nat.le_mul_of_pos_left _ (by decide))
  have hs := (Nat.mul_le_mul_right _ hsize).trans hsmall.le
  rw [Nat.mul_sub] at hs
  have hratio : 4 * b * 2^u ≤ (4*b + 1) * 3^v := by rw [add_mul, one_mul]; omega
  have hstart : a < b * 3^a :=
    (Nat.lt_pow_self (by decide : 1 < 3)).trans_le (Nat.le_mul_of_pos_left _ hb)
  obtain ⟨n, hbefore, hafter⟩ := crossing ha hstart (by positivity) hlt
  refine ⟨u*(n+1), a + v*(n+1), ?_, ?_⟩
  · rw [pow_mul, pow_add 3, pow_mul, pow_succ, pow_succ]
    calc
      _ = 4 * (a * (2^u)^n) * 2^u := by ring
      _ ≤ 4 * (b * 3^a * (3^v)^n) * 2^u := by gcongr
      _ = (4*b*2^u) * (3^a * (3^v)^n) := by ring
      _ ≤ ((4*b+1)*3^v) * (3^a * (3^v)^n) := by gcongr
      _ = _ := by ring
  · rw [pow_mul, pow_add 3, pow_mul]
    calc
      _ = 4 * (b * 3^a * (3^v)^(n+1)) := by ring
      _ ≤ 4 * (a * (2^u)^(n+1)) := by gcongr
      _ = (4 * a) * (2^u)^(n+1) := by ring
      _ ≤ _ := by gcongr; omega

#print axioms align
end RelaxedCollatz.Hole35Light.Sparse
