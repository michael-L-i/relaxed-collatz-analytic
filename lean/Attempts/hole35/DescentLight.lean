import Attempts.hole35.CellLight

/-!
# Track `hole35`, scoped attack round 30 (A557): the descent certificate, with explicit heads for `v ≤ 4`, and its W₂ form

Third light file.  A *base* is a non-increasing staircase with sum `2^h` and exponents `≤ h`; shifting it by `L − h` gives a
head of `2^L` with exponents in `[L − h, L]`.  Bases: `[0]` (`h = 0`), `[0, 0]` (`h = 2`), `[2, 0, 0]` (`h = 4`),
`[4, 2, 0, 0]` (`h = 6`): these are the edge cells `2^(h_v) ∈ F_v` for `v = 1, …, 4`.

* `head_of_base`    : a base gives `HeadF v (L − h) L (2^L)` for every `L ≥ h`.
* `descent_cert`    : `q + B_v = 2^L + 3^v r` and `r ∈ A_(L − h)` give `q ∈ A_L` (the descent step, A533/A535).
* `descent_v1 … descent_v4` : the instances with caps `L`, `L − 2`, `L − 4`, `L − 6`.
* `w2_descent`      : a W₂ cell holds if its descent parent is a member with the right cap.
-/

namespace RelaxedCollatz.Hole35Light

theorem head_of_base (base : List Nat) (h : Nat) (hc : cOf base = 2 ^ h) (hp : base.Pairwise (· ≥ ·))
    (hb : ∀ x ∈ base, x ≤ h) (L : Nat) (hL : h ≤ L) : HeadF base.length (L - h) L (2 ^ L) := by
  refine ⟨base.map (· + (L - h)), by simp, ?_, ?_, ?_⟩
  · exact hp.map _ (fun a b hab => Nat.add_le_add_right hab (L - h))
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := hb y hy
    omega
  · rw [cOf_map_add, hc, ← Nat.pow_add]
    congr 1
    omega

/-- **Descent certificate** for any base. -/
theorem descent_cert (base : List Nat) (h : Nat) (hc : cOf base = 2 ^ h) (hp : base.Pairwise (· ≥ ·))
    (hb : ∀ x ∈ base, x ≤ h) {L r q : Nat} (hL : h ≤ L)
    (hq : q + Bq base.length = 2 ^ L + 3 ^ base.length * r) (hr : InA (L - h) r) : InA L q :=
  descent (Nat.sub_le L h) (head_of_base base h hc hp hb L hL) hq hr

theorem descent_v1 {L r q : Nat} (hq : q + Bq 1 = 2 ^ L + 3 ^ 1 * r) (hr : InA L r) : InA L q :=
  descent_cert [0] 0 (by decide) (by decide) (by decide) (Nat.zero_le L) hq hr

theorem descent_v2 {L r q : Nat} (hL : 2 ≤ L) (hq : q + Bq 2 = 2 ^ L + 3 ^ 2 * r) (hr : InA (L - 2) r) : InA L q :=
  descent_cert [0, 0] 2 (by decide) (by decide) (by decide) hL hq hr

theorem descent_v3 {L r q : Nat} (hL : 4 ≤ L) (hq : q + Bq 3 = 2 ^ L + 3 ^ 3 * r) (hr : InA (L - 4) r) : InA L q :=
  descent_cert [2, 0, 0] 4 (by decide) (by decide) (by decide) hL hq hr

theorem descent_v4 {L r q : Nat} (hL : 6 ≤ L) (hq : q + Bq 4 = 2 ^ L + 3 ^ 4 * r) (hr : InA (L - 6) r) : InA L q :=
  descent_cert [4, 2, 0, 0] 6 (by decide) (by decide) (by decide) hL hq hr

/-- **Descent certificate for W₂ cells.** If the offset `q = 2^a mod 3^k − B_k` satisfies `q + B_v = 2^L + 3^v r` with
`L ≤ a` and the parent `r` is in `A_(L − h)` (for a base of length `v` and height `h`), the cell `(a, k)` holds. -/
theorem w2_descent (base : List Nat) (h : Nat) (hc : cOf base = 2 ^ h) (hp : base.Pairwise (· ≥ ·))
    (hb : ∀ x ∈ base, x ≤ h) {k a L r : Nat} (hρ : Bq k ≤ 2 ^ a % 3 ^ k) (hL : h ≤ L) (hLa : L ≤ a)
    (hq : (2 ^ a % 3 ^ k - Bq k) + Bq base.length = 2 ^ L + 3 ^ base.length * r) (hr : InA (L - h) r) :
    Steps (2 ^ a / 3 ^ k) 1 k a :=
  (w2_cell_iff k a hρ).mpr ((descent_cert base h hc hp hb hL hq hr).mono hLa)

/-- Control: the W₂ cell `(a, k) = (14, 9)` (`2^14 mod 3^9 = 16384 ≥ B_9 = 9841`, offset `6543` in block 12, valuation 1,
parent `r = 816 = mOf [8, 5, 5, 3]`).  Since `⌊2^14/3^9⌋ = 0` this is the edge cell E(9): `0` reaches `1` with 9 triplings
and 14 halvings. -/
example : Steps (2 ^ 14 / 3 ^ 9) 1 9 14 :=
  w2_descent [0] 0 (by decide) (by decide) (by decide) (L := 12) (r := 816) (by decide) (by decide) (by decide)
    (by decide) ⟨[8, 5, 5, 3], by decide, by decide, by decide⟩

#print axioms descent_cert
#print axioms w2_descent

end RelaxedCollatz.Hole35Light
