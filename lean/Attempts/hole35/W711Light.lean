import Attempts.hole35.MirrorGameLight

/-!
# Track `hole35`, round 431 (ledger A955): the `w = 7` and `w = 11` raising families (δ = 3), all `k`

Paper: notes §1977–§1980.  Census (A953) showed unbounded `(k+3, k)` twisted staircases for `w = 7, 11`.  They are
uniform for `k = n + 7`:

* `w = 7`  : `[n+9, n+9, n+9] ++ S n`, `S n = [n+8, …, 9, 4, 0, 0, 0]`, `cOf (S n) + 512·2^n = 567·3^n`.
* `w = 11` : `[n+6]×3 ++ [n+5]×3 ++ R n`, `R n = [n+4, …, 5, 0]`, `cOf (R n) + 32·2^n = 33·3^n`.
Both give `cOf = w·(3^(n+7) − 2^(n+10))`, so (`stair_raise_w`, `s₀ = 0`) one base on a `w = 7` or `w = 11` line with
head `≤ s − 1` reaches `(s + n + 10, v + n + 7)` for every `n` — every point three lines up above a fixed level.
With `w = 1` (A948/A949) and `w = 5` (A953) these are the line families now closable from one base.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

def S7 : Nat → List Nat
  | 0 => [4, 0, 0, 0]
  | n + 1 => (n + 9) :: S7 n

def R11 : Nat → List Nat
  | 0 => [0]
  | n + 1 => (n + 5) :: R11 n

theorem S7_cOf : ∀ n, cOf (S7 n) + 512 * 2 ^ n = 567 * 3 ^ n := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [S7, cOf]
    have e1 : 2 ^ (n + 9) = 512 * 2 ^ n := by rw [Nat.pow_add]; norm_num; ring
    rw [e1, Nat.pow_succ, Nat.pow_succ]
    omega

theorem R11_cOf : ∀ n, cOf (R11 n) + 32 * 2 ^ n = 33 * 3 ^ n := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [R11, cOf]
    have e1 : 2 ^ (n + 5) = 32 * 2 ^ n := by rw [Nat.pow_add]; norm_num; ring
    rw [e1, Nat.pow_succ, Nat.pow_succ]
    omega

theorem S7_len : ∀ n, (S7 n).length = n + 4 := by
  intro n; induction n with
  | zero => rfl
  | succ n ih => simp [S7, ih]

theorem R11_len : ∀ n, (R11 n).length = n + 1 := by
  intro n; induction n with
  | zero => rfl
  | succ n ih => simp [R11, ih]

theorem S7_bound : ∀ n, ∀ x ∈ S7 n, x ≤ n + 8 := by
  intro n; induction n with
  | zero => decide
  | succ n ih =>
    intro x hx
    simp only [S7, List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · have := ih x hx; omega

theorem R11_bound : ∀ n, ∀ x ∈ R11 n, x ≤ n + 4 := by
  intro n; induction n with
  | zero => decide
  | succ n ih =>
    intro x hx
    simp only [R11, List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · have := ih x hx; omega

theorem S7_pairwise : ∀ n, (S7 n).Pairwise (· ≥ ·) := by
  intro n; induction n with
  | zero => decide
  | succ n ih =>
    simp only [S7]
    exact List.Pairwise.cons (fun x hx => by have := S7_bound n x hx; omega) ih

theorem R11_pairwise : ∀ n, (R11 n).Pairwise (· ≥ ·) := by
  intro n; induction n with
  | zero => decide
  | succ n ih =>
    simp only [R11]
    exact List.Pairwise.cons (fun x hx => by have := R11_bound n x hx; omega) ih

def e7 (n : Nat) : List Nat := [n + 9, n + 9, n + 9] ++ S7 n
def e11 (n : Nat) : List Nat := [n + 6, n + 6, n + 6, n + 5, n + 5, n + 5] ++ R11 n

theorem e7_cOf (n : Nat) : cOf (e7 n) + 7 * 2 ^ (n + 10) = 7 * 3 ^ (n + 7) := by
  have h := S7_cOf n
  simp only [e7, List.cons_append, List.nil_append, cOf]
  have a1 : 2 ^ (n + 9) = 512 * 2 ^ n := by rw [Nat.pow_add]; norm_num; ring
  have a2 : 2 ^ (n + 10) = 1024 * 2 ^ n := by rw [Nat.pow_add]; norm_num; ring
  have a3 : 3 ^ (n + 7) = 2187 * 3 ^ n := by rw [Nat.pow_add]; norm_num; ring
  rw [a1, a2, a3]
  omega

theorem e11_cOf (n : Nat) : cOf (e11 n) + 11 * 2 ^ (n + 10) = 11 * 3 ^ (n + 7) := by
  have h := R11_cOf n
  simp only [e11, List.cons_append, List.nil_append, cOf]
  have a1 : 2 ^ (n + 6) = 64 * 2 ^ n := by rw [Nat.pow_add]; norm_num; ring
  have a0 : 2 ^ (n + 5) = 32 * 2 ^ n := by rw [Nat.pow_add]; norm_num; ring
  have a2 : 2 ^ (n + 10) = 1024 * 2 ^ n := by rw [Nat.pow_add]; norm_num; ring
  have a3 : 3 ^ (n + 7) = 2187 * 3 ^ n := by rw [Nat.pow_add]; norm_num; ring
  rw [a1, a0, a2, a3]
  omega

theorem e7_pairwise (n : Nat) : (e7 n).Pairwise (· ≥ ·) := by
  simp only [e7, List.cons_append, List.nil_append]
  have hb := S7_bound n
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (S7_pairwise n)))
  all_goals intro x hx; try simp only [List.mem_cons] at hx
  · rcases hx with rfl | rfl | hx <;> [omega; omega; (have := hb x hx; omega)]
  · rcases hx with rfl | hx <;> [omega; (have := hb x hx; omega)]
  · have := hb x hx; omega

theorem e11_pairwise (n : Nat) : (e11 n).Pairwise (· ≥ ·) := by
  simp only [e11, List.cons_append, List.nil_append]
  have hb := R11_bound n
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
    (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (R11_pairwise n))))))
  all_goals intro x hx; try simp only [List.mem_cons] at hx
  all_goals (repeat' rcases hx with rfl | hx) <;> first | omega | (have := hb x hx; omega)

theorem e7_bound (n : Nat) : ∀ x ∈ e7 n, x ≤ n + 9 := by
  intro x hx; simp only [e7, List.cons_append, List.nil_append, List.mem_cons] at hx
  rcases hx with rfl | rfl | rfl | hx
  · rfl
  · rfl
  · rfl
  · have := S7_bound n x hx; omega

theorem e11_bound (n : Nat) : ∀ x ∈ e11 n, x ≤ n + 6 := by
  intro x hx; simp only [e11, List.cons_append, List.nil_append, List.mem_cons] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | hx <;> first | omega | (have := R11_bound n x hx; omega)

theorem e7_len (n : Nat) : (e7 n).length = n + 7 := by simp [e7, S7_len]; try omega
theorem e11_len (n : Nat) : (e11 n).length = n + 7 := by simp [e11, R11_len]; try omega

/-- **`w = 7` lines: every point three lines up, at every level.** -/
theorem w7_raise {K z R H s v : Nat} (hs : 2 ≤ s) (hH : H ≤ s - 1) (hr : Rep z R H)
    (hz : 2 * z + 7 * 2 ^ s = K * 3 ^ v + 1) (n : Nat) :
    ∃ z', Rep z' (R + (n + 7)) (s + n + 8) ∧ 2 * z' + 7 * 2 ^ (s + (n + 10)) = K * 3 ^ (v + (n + 7)) + 1 := by
  have h := e7_cOf n
  have hjk : 2 ^ (n + 10) ≤ 3 ^ (n + 7) := by omega
  have hc : cOf (e7 n) = 2 ^ 0 * (7 * (3 ^ (n + 7) - 2 ^ (n + 10))) := by rw [Nat.mul_sub]; omega
  obtain ⟨z', hr', hz'⟩ := stair_raise_w (s0 := 0) (Me := n + 9) (e7_pairwise n) (e7_len n) (e7_bound n) hc hjk
    (by omega) (by omega) hr hz
  exact ⟨z', hr'.mono le_rfl (by omega), hz'⟩

/-- **`w = 11` lines: every point three lines up, at every level.** -/
theorem w11_raise {K z R H s v : Nat} (hs : 2 ≤ s) (hH : H ≤ s - 1) (hr : Rep z R H)
    (hz : 2 * z + 11 * 2 ^ s = K * 3 ^ v + 1) (n : Nat) :
    ∃ z', Rep z' (R + (n + 7)) (s + n + 5) ∧ 2 * z' + 11 * 2 ^ (s + (n + 10)) = K * 3 ^ (v + (n + 7)) + 1 := by
  have h := e11_cOf n
  have hjk : 2 ^ (n + 10) ≤ 3 ^ (n + 7) := by omega
  have hc : cOf (e11 n) = 2 ^ 0 * (11 * (3 ^ (n + 7) - 2 ^ (n + 10))) := by rw [Nat.mul_sub]; omega
  obtain ⟨z', hr', hz'⟩ := stair_raise_w (s0 := 0) (Me := n + 6) (e11_pairwise n) (e11_len n) (e11_bound n) hc hjk
    (by omega) (by omega) hr hz
  exact ⟨z', hr'.mono le_rfl (by omega), hz'⟩

#print axioms e7_cOf
#print axioms e11_cOf
#print axioms w7_raise
#print axioms w11_raise

end RelaxedCollatz.Hole35Light
