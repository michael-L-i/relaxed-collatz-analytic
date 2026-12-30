import Attempts.hole35.MersenneRayLight

/-!
# Track `hole35`, round 361 (ledger A885): off-ray walks from Mersenne numbers

Paper: notes §1706–§1709.  Round 360 showed that freedom *along* the repunit ray (choice of exit) cannot shorten the
rise from `2^k − 1` (exits grow like `9^t/4`).  The surviving case is freedom *off* the ray: tripling at an even value
during the first `k` halvings.  Those halvings track a walk of the 2-adic point `−1`, i.e. a mirror walk
`b ↦ 3b − 1`, `b ↦ b/2` from `b = 1`.  A mirror walk returning to `1` with `k` halvings and `v` triplings is exactly a
staircase identity `cOf l + 2^k = 3^v` (`MR k v`), and it carries `2^k − 1` to `3^v − 1` (`offray_steps`).

* `MR`, `offray_steps`, `mr_rise_lower` (any such return has `2^(k+1) ≤ 3^v + 1`, so the rise is at least 2),
  `mersenne_reach_of_MR`, `mersenne_descends_of_MR` (if `3^v − 1 = 2^j q` with `q < 2^k − 1`, the Mersenne number
  descends below itself), and a kernel-checked instance at `k = 10` (`2^10 − 1 → 3^7 − 1 → … → 205`).
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

/-- **Mirror return identity** `MR k v`: a non-increasing staircase of length `v`, exponents `≤ k`, with
`cOf l + 2^k = 3^v`.  Equivalently (by `reach_identity` applied to the mirror game) a relaxed `3x − 1` cycle through `1`
with `v` triplings and `k` halvings. -/
def MR (k v : Nat) : Prop :=
  ∃ l : List Nat, l.length = v ∧ l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, x ≤ k) ∧ cOf l + 2 ^ k = 3 ^ v

/-- **Off-ray transfer** (notes §1707): a mirror return carries `2^k − 1` to `3^v − 1` with `v` triplings and `k`
halvings. -/
theorem offray_steps {k v n m : Nat} (hn : n + 1 = 2 ^ k) (hm : m + 1 = 3 ^ v) (h : MR k v) : Steps n m v k := by
  obtain ⟨l, hl, hp, hb, he⟩ := h
  refine (reach_identity n m v k).mpr ⟨l, hl, hp, hb, ?_⟩
  have e1 : 3 ^ v * n + cOf l + 3 ^ v = 3 ^ v * 2 ^ k + cOf l := by
    rw [← hn]; ring
  have e2 : 2 ^ k * m + 3 ^ v = 3 ^ v * 2 ^ k + cOf l := by
    have : 2 ^ k * m + 3 ^ v = 2 ^ k * (m + 1) + cOf l := by rw [← he]; ring
    rw [this, hm]; ring
  exact Nat.add_right_cancel (e1.trans e2.symm)

/-- **Rise lower bound** (notes §1707): every mirror return has `2^(k+1) ≤ 3^v + 1`; so an off-ray walk from `2^k − 1`
that has used exactly `k` halvings sits at `3^v − 1 ≥ 2^(k+1) − 2`. -/
theorem mr_rise_lower {k v : Nat} (h : MR k v) : 2 * 2 ^ k ≤ 3 ^ v + 1 := by
  obtain ⟨l, hl, _, _, he⟩ := h
  have h1 := cOf_eq l
  have h2 := two_Bq l.length
  rw [hl] at h1 h2
  omega

/-- Reachability transfer: `Reach (3^v − 1) → Reach (2^k − 1)` whenever `MR k v`. -/
theorem mersenne_reach_of_MR {k v n m : Nat} (hk : 1 ≤ k) (hn : n + 1 = 2 ^ k) (hm : m + 1 = 3 ^ v)
    (h : MR k v) (hr : Reach m) : Reach n := by
  have hpos : 0 < n := by
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  exact reach_of_steps (offray_steps hn hm h) hpos hr

/-- **Conditional self-descent of Mersenne numbers** (notes §1708): if `MR k v` and `3^v − 1 = 2^j q` with `q < 2^k − 1`,
then `2^k − 1` forward-reaches the smaller value `q` (so strong induction closes at `2^k − 1`). -/
theorem mersenne_descends_of_MR {k v j n m q : Nat} (hn : n + 1 = 2 ^ k) (hm : m + 1 = 3 ^ v)
    (h : MR k v) (hq : m = 2 ^ j * q) : Steps n q v (k + j) := by
  have h1 := offray_steps hn hm h
  have h2 : Steps m q 0 j := by rw [hq]; exact steps_halve j q
  simpa using Steps.trans h1 h2

/-- Strong-induction form: below-coverage at `2^k − 1` plus `MR k v` and a halving continuation gives `Reach (2^k − 1)`. -/
theorem mersenne_reach_of_MR_below {k v j n m q : Nat} (hk : 1 ≤ k) (hn : n + 1 = 2 ^ k) (hm : m + 1 = 3 ^ v)
    (h : MR k v) (hq : m = 2 ^ j * q) (hlt : q < n) (hbelow : ∀ x, 0 < x → x < n → Reach x) : Reach n := by
  have hpos : 0 < n := by
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · subst h0
      have : m = 0 := by simpa using hq
      have : 1 ≤ 3 ^ v := Nat.one_le_pow _ _ (by norm_num)
      have h3 := mr_rise_lower h
      have h4 : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      omega
    · exact h0
  exact reach_of_steps (mersenne_descends_of_MR hn hm h hq) hpos (hbelow q hq0 hlt)

/-- **Equality below the bound** (notes §1709): for a staircase, the congruence `cOf l ≡ 3^v − 2^k (mod 3^v)` together
with the size bound `cOf l + 2^k < 2·3^v` already gives the mirror return.  (The congruence is triangular: digit `j`
fixes only the parity of the `j`-th exponent; so the whole content of `MR` is the size bound.) -/
theorem MR_of_congr {k v : Nat} (l : List Nat) (hl : l.length = v) (hp : l.Pairwise (· ≥ ·)) (hb : ∀ x ∈ l, x ≤ k)
    (hk : 2 ^ k ≤ 3 ^ v) (hc : cOf l % 3 ^ v = (3 ^ v - 2 ^ k) % 3 ^ v) (hs : cOf l + 2 ^ k < 2 * 3 ^ v) : MR k v := by
  refine ⟨l, hl, hp, hb, ?_⟩
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hM : 0 < 3 ^ v := by positivity
  have hN : (3 ^ v - 2 ^ k) % 3 ^ v = 3 ^ v - 2 ^ k := Nat.mod_eq_of_lt (by omega)
  have hd := Nat.mod_add_div (cOf l) (3 ^ v)
  rw [hc, hN] at hd
  have hq : cOf l / 3 ^ v = 0 := by
    by_contra hne
    have h2 : 3 ^ v ≤ 3 ^ v * (cOf l / 3 ^ v) := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)
    omega
  rw [hq, Nat.mul_zero, Nat.add_zero] at hd
  omega

/-- The `k = 10` mirror return (walk `TTThThTThThhhhhhh`, `v = 7`, staircase `[3,2,2,1,0,0,0]`). -/
theorem MR_10_7 : MR 10 7 := ⟨[3, 2, 2, 1, 0, 0, 0], rfl, by decide, by decide, by decide⟩

/-- Control instance: `1023 = 2^10 − 1` reaches `2186 = 3^7 − 1` in 7 triplings, 10 halvings (no ray climb to
`3^10 − 1`), then `2186 → 1093 → 3280 → 205 < 1023`. -/
example : Steps 1023 2186 7 10 := offray_steps (by norm_num) (by norm_num) MR_10_7
example : Steps 1023 205 8 15 := by
  have h1 := offray_steps (n := 1023) (m := 2186) (by norm_num) (by norm_num) MR_10_7
  have h2 : Steps 2186 205 1 5 :=
    Steps.half (by norm_num) (Steps.triple (by simpa using steps_halve 4 205))
  simpa using Steps.trans h1 h2

#print axioms offray_steps
#print axioms mr_rise_lower
#print axioms mersenne_reach_of_MR_below
#print axioms MR_of_congr

end RelaxedCollatz.Hole35Light
