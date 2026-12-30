import Attempts.hole35.LDLight

/-!
# Track `hole35`, round 429 (ledger A953): a general line that IS reachable — the `w = 5` raising family, all `k`

Paper: notes §1969–§1972.  `no_line_lowering` (LDLight) and `LP` show twisted moves never lower the line and preserve it
only for `w = 1`.  But single raising moves `(k + δ, k)` exist for all large `k` for some `w > 1` (census k ≤ 12:
`w = 5` from `δ = 2`; `w = 7, 11` from `δ = 3`).  The `w = 5`, `δ = 2` family is uniform:

* `g5 k` : `[k+3, k+3, k+2, …, 8, 1, 0, 0]` (`g5 5 = [8,8,1,0,0]`, `g5 (k+1) = (k+4) :: (k+4) :: tail (g5 k)`).
* `g5_cOf` : `cOf (g5 k) = 2·5·(3^k − 2^(k+2))` for all `k ≥ 5`.
* `stair_raise_w` : the twisted raise for `w`-lines `2z + w·2^s = K·3^v + 1` (coefficient- and `w`-general).
* `w5_raise` : a base on a `w = 5` line with head `≤ s − 2` reaches `(s + k + 2, v + k)` for EVERY `k ≥ 5`, i.e. every
  point two lines up above a fixed level — so general (non-two-unit) lines are not out of reach.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

/-- The `w = 5`, `δ = 2` digit lists. -/
def g5 : Nat → List Nat
  | 0 => [8, 8, 1, 0, 0]
  | n + 1 => (n + 9) :: (n + 9) :: (g5 n).tail

theorem g5_head : ∀ n, (g5 n).head? = some (n + 8) := by
  intro n; cases n <;> rfl

theorem g5_len : ∀ n, (g5 n).length = n + 5 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [g5, List.length_cons, List.length_tail, ih]; omega

theorem g5_bound : ∀ n, ∀ x ∈ g5 n, x ≤ n + 8 := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    intro x hx
    simp only [g5, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · omega
    · omega
    · have := ih x (List.mem_of_mem_tail hx); omega

theorem g5_pairwise : ∀ n, (g5 n).Pairwise (· ≥ ·) := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [g5]
    have ht : (g5 n).tail.Pairwise (· ≥ ·) := ih.sublist (List.tail_sublist _)
    have hb : ∀ x ∈ (g5 n).tail, x ≤ n + 8 := fun x hx => g5_bound n x (List.mem_of_mem_tail hx)
    refine List.Pairwise.cons (fun x hx => ?_) (List.Pairwise.cons (fun x hx => ?_) ht)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact le_rfl
      · have := hb x hx; omega
    · have := hb x hx; omega

theorem g5_cOf : ∀ n, cOf (g5 n) + 10 * 2 ^ (n + 7) = 10 * 3 ^ (n + 5) := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    -- cOf (g5 (n+1)) = 2^(n+9) + 3·(cOf (g5 n) + 2^(n+9) − 2^(n+8))
    obtain ⟨tl, htl⟩ : ∃ tl, g5 n = (n + 8) :: tl := by
      cases n with
      | zero => exact ⟨[8, 1, 0, 0], rfl⟩
      | succ m => exact ⟨(m + 9) :: (g5 m).tail, rfl⟩
    have hdef : g5 (n + 1) = (n + 9) :: (n + 9) :: tl := by simp [g5, htl]
    rw [htl] at ih
    rw [hdef]
    simp only [cOf] at ih ⊢
    have e1 : 2 ^ (n + 9) = 2 * 2 ^ (n + 8) := by rw [Nat.pow_succ]; ring
    have e2 : 2 ^ (n + 1 + 7) = 2 * 2 ^ (n + 7) := by rw [show n + 1 + 7 = (n + 7) + 1 by ring, Nat.pow_succ]; ring
    have e3 : 2 ^ (n + 8) = 2 * 2 ^ (n + 7) := by rw [Nat.pow_succ]; ring
    have e4 : 3 ^ (n + 1 + 5) = 3 * 3 ^ (n + 5) := by rw [show n + 1 + 5 = (n + 5) + 1 by ring, Nat.pow_succ]; ring
    rw [e1, e2, e4]; rw [e3] at ih
    generalize 2 ^ (n + 7) = P at ih ⊢
    generalize 3 ^ (n + 5) = T at ih ⊢
    omega

/-- The twisted raise for `w`-lines. -/
theorem stair_raise_w {K w z R H s v j k s0 Me : Nat} {e : List Nat} (hp : e.Pairwise (· ≥ ·))
    (hlen : e.length = k) (hmax : ∀ x ∈ e, x ≤ Me) (hc : cOf e = 2 ^ s0 * (w * (3 ^ k - 2 ^ j)))
    (hjk : 2 ^ j ≤ 3 ^ k) (hE : s0 + 2 ≤ s) (hH : H ≤ s - 1 - s0) (hr : Rep z R H)
    (hz : 2 * z + w * 2 ^ s = K * 3 ^ v + 1) :
    ∃ z', Rep z' (R + k) (s - 1 - s0 + Me) ∧ 2 * z' + w * 2 ^ (s + j) = K * 3 ^ (v + k) + 1 := by
  obtain ⟨l, hpl, hdl, hll, hml⟩ := hr
  set E := s - 1 - s0 with hEdef
  refine ⟨mOf (e.map (· + E) ++ l), ⟨e.map (· + E) ++ l, ?_, ?_, ?_, rfl⟩, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨hp.map _ (fun x y hxy => by omega), hpl, ?_⟩
    intro x hx y hy
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hx
    have := (hdl y hy).2; omega
  · intro y hy
    rcases List.mem_append.mp hy with h | h
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
      have := hmax u hu; omega
    · have := hdl y h; omega
  · simp [hlen]; omega
  · rw [mOf_append, List.length_map, hlen, hml]
    have hmap := cOf_map_add E e
    have heq := cOf_eq (e.map (· + E))
    rw [List.length_map, hlen, hmap, hc] at heq
    have hB := two_Bq k
    have eT : 2 ^ E * 2 ^ s0 = 2 ^ (s - 1) := by rw [← Nat.pow_add]; congr 1; omega
    have e1 : 2 ^ s = 2 * 2 ^ (s - 1) := by rw [← Nat.pow_succ']; congr 1; omega
    have e2 : 2 ^ (s + j) = 2 * 2 ^ (s - 1) * 2 ^ j := by
      rw [show s + j = (s - 1) + j + 1 by omega, Nat.pow_succ, Nat.pow_add]; ring
    have e3 : K * 3 ^ (v + k) = 3 ^ k * (K * 3 ^ v) := by rw [Nat.pow_add]; ring
    rw [← mul_assoc, eT] at heq
    rw [e1] at hz; rw [e2, e3]
    have hsub : 2 ^ (s - 1) * (w * (3 ^ k - 2 ^ j)) + w * (2 ^ (s - 1) * 2 ^ j) =
        w * (2 ^ (s - 1) * 3 ^ k) := by
      rw [Nat.mul_sub, Nat.mul_sub]
      have : w * 2 ^ j ≤ w * 3 ^ k := Nat.mul_le_mul_left _ hjk
      have h2 : 2 ^ (s - 1) * (w * 2 ^ j) ≤ 2 ^ (s - 1) * (w * 3 ^ k) := Nat.mul_le_mul_left _ this
      have h3 : 2 ^ (s - 1) * (w * 2 ^ j) = w * (2 ^ (s - 1) * 2 ^ j) := by ring
      have h4 : 2 ^ (s - 1) * (w * 3 ^ k) = w * (2 ^ (s - 1) * 3 ^ k) := by ring
      omega
    have hzT : 3 ^ k * (2 * z + w * (2 * 2 ^ (s - 1))) = 3 ^ k * (K * 3 ^ v + 1) := by rw [hz]
    generalize mOf (e.map (· + E)) = X at heq ⊢
    generalize 2 ^ (s - 1) * (w * (3 ^ k - 2 ^ j)) = Y at heq hsub
    nlinarith [heq, hsub, hzT, hB]

/-- **`w = 5` lines are reachable two lines up, at every level `k ≥ 5`.** -/
theorem w5_raise {K z R H s v : Nat} (hs : 3 ≤ s) (hH : H ≤ s - 2) (hr : Rep z R H)
    (hz : 2 * z + 5 * 2 ^ s = K * 3 ^ v + 1) (n : Nat) :
    ∃ z', Rep z' (R + (n + 5)) (s + n + 6) ∧ 2 * z' + 5 * 2 ^ (s + (n + 7)) = K * 3 ^ (v + (n + 5)) + 1 := by
  have hc : cOf (g5 n) = 2 ^ 1 * (5 * (3 ^ (n + 5) - 2 ^ (n + 7))) := by
    have h := g5_cOf n
    have hle : 2 ^ (n + 7) ≤ 3 ^ (n + 5) := by
      have : 10 * 2 ^ (n + 7) ≤ 10 * 3 ^ (n + 5) := by omega
      omega
    rw [Nat.mul_sub]; omega
  have hjk : 2 ^ (n + 7) ≤ 3 ^ (n + 5) := by have := g5_cOf n; omega
  obtain ⟨z', hr', hz'⟩ := stair_raise_w (s0 := 1) (Me := n + 8) (g5_pairwise n) (g5_len n) (g5_bound n) hc hjk
    (by omega) (by omega) hr hz
  exact ⟨z', hr'.mono le_rfl (by omega), hz'⟩

#print axioms g5_cOf
#print axioms stair_raise_w
#print axioms w5_raise

end RelaxedCollatz.Hole35Light
