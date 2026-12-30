import Attempts.hole35.OneEvenLight

/-!
# Track `hole35`, round 464 (ledger A988): E-leg decomposition and the odd-power entry of every staircase cycle

Paper: notes §2049–§2052.  Generalises A987 (`split_one`) and pins down how a cycle reaches its power of two.

* `legs_of_RE` : a relaxed path with `e` even triplings is a chain of `e + 1` ordinary 3x − 1 legs glued at even
  points `z ↦ 3z − 1`.
* `RR_last` : the last move of a nonempty relaxed path.
* `pow_entry` : a relaxed path into `2^i` with `≥ 1` tripling ends `… → w →(×3−1) 2^m → … → 2^i` (`m ≥ i`, only halvings
  after the tripling), with `m` **odd**.
* `cycle_entry` : **every staircase cycle `RR (2^s) (2^s) k j` (`k ≥ 1`) contains `w = (2^m + 1)/3` with `m` odd,
  `m ≥ s`, followed by the `m − s` halvings `2^m → … → 2^s`.**
* `cycle_member_lower` : every element `x` of a cycle at `(j, k)` has `B_k ≤ x·(3^k − 2^j)` (rotation + `stair_scale_lower`).
* `min_scale_entry` : at the minimal scale (`2^(s−1)·D < B_k`) every cycle element exceeds `2^(s−1)`, and the entry
  power has `m` odd, **`m ≥ s + 1`**.  (Census cycles k ≤ 12: `m − s ∈ {3, 5, 8, 9}` and `2^s` is the cycle minimum —
  computed, not proved; an earlier paper claim via `high_region` was wrong and is withdrawn.)
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

inductive Legs : Nat → Nat → Nat → Prop
  | base {x y t h : Nat} : RE x y t h 0 → Legs x y 0
  | glue {x z y t h e : Nat} : RE x z t h 0 → 1 ≤ z → z % 2 = 0 → Legs (3 * z - 1) y e → Legs x y (e + 1)

theorem Legs_tripO {x y e : Nat} (hx : x % 2 = 1) (hl : Legs (3 * x - 1) y e) : Legs x y e := by
  cases hl with
  | base r => exact Legs.base (RE.tripO hx r)
  | glue r hz1 hz2 hl' => exact Legs.glue (RE.tripO hx r) hz1 hz2 hl'

theorem Legs_half {x y e : Nat} (hx : x % 2 = 0) (hl : Legs (x / 2) y e) : Legs x y e := by
  cases hl with
  | base r => exact Legs.base (RE.half hx r)
  | glue r hz1 hz2 hl' => exact Legs.glue (RE.half hx r) hz1 hz2 hl'

theorem legs_of_RE {x y t h e : Nat} (hr : RE x y t h e) : Legs x y e := by
  induction hr with
  | refl x => exact Legs.base (RE.refl x)
  | tripO hx _ ih => exact Legs_tripO hx ih
  | @tripE x y t h e hx hx2 _ ih => exact Legs.glue (RE.refl x) hx hx2 ih
  | half hx _ ih => exact Legs_half hx ih

theorem RR_zero {a b t h : Nat} (hr : RR a b t h) : t = 0 → h = 0 → a = b := by
  cases hr with
  | refl => intros; rfl
  | trip _ _ => intro h; omega
  | half _ _ => intro _ h; omega

theorem RR_last {x y t h : Nat} (hr : RR x y t h) : 0 < t + h →
    (∃ w t', t = t' + 1 ∧ 1 ≤ w ∧ 3 * w - 1 = y ∧ RR x w t' h) ∨
    (∃ w h', h = h' + 1 ∧ w % 2 = 0 ∧ w / 2 = y ∧ RR x w t h') := by
  induction hr with
  | refl => intro h; omega
  | @trip x y t h hx r ih =>
    intro _
    by_cases h0 : t + h = 0
    · have := RR_zero r (by omega) (by omega)
      exact Or.inl ⟨x, 0, by omega, hx, this, by
        have ht : t = 0 := by omega
        have hh : h = 0 := by omega
        subst ht; subst hh; exact RR.refl x⟩
    · rcases ih (by omega) with ⟨w, t', ht, hw, hy, r'⟩ | ⟨w, h', hh, hw, hy, r'⟩
      · exact Or.inl ⟨w, t' + 1, by omega, hw, hy, RR.trip hx r'⟩
      · exact Or.inr ⟨w, h', hh, hw, hy, RR.trip hx r'⟩
  | @half x y t h hx r ih =>
    intro _
    by_cases h0 : t + h = 0
    · have := RR_zero r (by omega) (by omega)
      exact Or.inr ⟨x, 0, by omega, hx, this, by
        have ht : t = 0 := by omega
        have hh : h = 0 := by omega
        subst ht; subst hh; exact RR.refl x⟩
    · rcases ih (by omega) with ⟨w, t', ht, hw, hy, r'⟩ | ⟨w, h', hh, hw, hy, r'⟩
      · exact Or.inl ⟨w, t', ht, hw, hy, RR.half hx r'⟩
      · exact Or.inr ⟨w, h' + 1, by omega, hw, hy, RR.half hx r'⟩

theorem odd_of_pow_entry {w m : Nat} (hw : 1 ≤ w) (h : 3 * w - 1 = 2 ^ m) : m % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
  · exfalso
    obtain ⟨n, rfl⟩ : ∃ n, m = 2 * n := ⟨m / 2, by omega⟩
    have h4 : 2 ^ (2 * n) % 3 = 1 := by
      rw [Nat.pow_mul, Nat.pow_mod]; norm_num
    omega
  · exact h1

theorem pow_entry {x : Nat} : ∀ (h i t : Nat), RR x (2 ^ i) t h → 1 ≤ t →
    ∃ m w t' hh, i ≤ m ∧ m % 2 = 1 ∧ 1 ≤ w ∧ 3 * w - 1 = 2 ^ m ∧ t = t' + 1 ∧ hh + (m - i) = h ∧
      RR x w t' hh := by
  intro h
  induction h with
  | zero =>
    intro i t hr ht
    rcases RR_last hr (by omega) with ⟨w, t', ht', hw, hy, r'⟩ | ⟨w, h', hh, -, -, -⟩
    · exact ⟨i, w, t', 0, le_rfl, odd_of_pow_entry hw hy, hw, hy, ht', by omega, r'⟩
    · omega
  | succ h ih =>
    intro i t hr ht
    rcases RR_last hr (by omega) with ⟨w, t', ht', hw, hy, r'⟩ | ⟨w, h', hh, hw, hy, r'⟩
    · exact ⟨i, w, t', h + 1, le_rfl, odd_of_pow_entry hw hy, hw, hy, ht', by omega, r'⟩
    · have hh' : h' = h := by omega
      subst hh'
      have hw2 : w = 2 ^ (i + 1) := by rw [Nat.pow_succ]; omega
      rw [hw2] at r'
      obtain ⟨m, w', t'', hh2, him, hm, hw', hy', ht'', hsum, r''⟩ := ih (i + 1) t r' ht
      exact ⟨m, w', t'', hh2, by omega, hm, hw', hy', ht'', by omega, r''⟩

/-- **Every staircase cycle enters its power of two from `(2^m + 1)/3` with `m` odd, `m ≥ s`.** -/
theorem cycle_entry {s k j : Nat} (hr : RR (2 ^ s) (2 ^ s) k j) (hk : 1 ≤ k) :
    ∃ m w hh, s ≤ m ∧ m % 2 = 1 ∧ 3 * w - 1 = 2 ^ m ∧ hh + (m - s) = j ∧ RR (2 ^ s) w (k - 1) hh := by
  obtain ⟨m, w, t', hh, hm, hodd, -, hy, ht, hsum, r⟩ := pow_entry j s k hr hk
  exact ⟨m, w, hh, hm, hodd, hy, hsum, by rw [ht, Nat.add_sub_cancel]; exact r⟩

#print axioms legs_of_RE
#print axioms RR_last
#print axioms pow_entry
#print axioms cycle_entry

/-- **Cycle members are large**: every element `x` of a relaxed cycle at `(j, k)` has `B_k ≤ x·(3^k − 2^j)`
(rotate the cycle to start at `x`, read it as a staircase at scale `x`, apply `stair_scale_lower`). -/
theorem cycle_member_lower {q x k j t₁ h₁ t₂ h₂ : Nat} (h1 : RR q x t₁ h₁) (h2 : RR x q t₂ h₂)
    (ht : t₁ + t₂ = k) (hh : h₁ + h₂ = j) (hk : 1 ≤ k) (hjk : 2 ^ j ≤ 3 ^ k) (hx : 0 < x) :
    Bq k ≤ x * (3 ^ k - 2 ^ j) := by
  have hc : RR x x k j := by
    have := RR_trans h2 h1
    rwa [show t₂ + t₁ = k by omega, show h₂ + h₁ = j by omega] at this
  obtain ⟨e, hl, -, -, hce⟩ := (stair_iff_cycle hk hjk hx).mpr hc
  have := stair_scale_lower hce
  rwa [hl] at this

/-- **Minimal-scale entry**: at the minimal scale (`2^(s−1)·D < B_k`) the entry power has `m ≥ s + 1`, `m` odd. -/
theorem min_scale_entry {s k j : Nat} (hr : RR (2 ^ s) (2 ^ s) k j) (hk : 1 ≤ k) (hjk : 2 ^ j ≤ 3 ^ k)
    (_hs : 1 ≤ s) (hmin : 2 ^ (s - 1) * (3 ^ k - 2 ^ j) < Bq k) :
    ∃ m w, s + 1 ≤ m ∧ m % 2 = 1 ∧ 3 * w - 1 = 2 ^ m ∧ Bq k ≤ w * (3 ^ k - 2 ^ j) := by
  obtain ⟨m, w, hh, hm, hodd, hy, hsum, r⟩ := cycle_entry hr hk
  have hw1 : 1 ≤ w := by have := Nat.two_pow_pos m; omega
  have hback : RR w (2 ^ s) 1 (m - s) := by
    have hh2 := RR_halves (m - s) (2 ^ s)
    rw [← Nat.pow_add, show m - s + s = m by omega, ← hy] at hh2
    simpa using RR.trip hw1 hh2
  have hb := cycle_member_lower r hback (by omega) (by omega) hk hjk (by omega)
  refine ⟨m, w, ?_, hodd, hy, hb⟩
  by_contra hlt
  have hpm : 2 ^ m ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e2 : 2 ^ s = 2 * 2 ^ (s - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hp1 : 1 ≤ 2 ^ (s - 1) := Nat.one_le_two_pow
  have h3w : 3 * w ≤ 3 * 2 ^ (s - 1) := by omega
  have := Nat.mul_le_mul_right (3 ^ k - 2 ^ j) h3w
  have := Nat.mul_le_mul_left 3 hb
  nlinarith

#print axioms cycle_member_lower
#print axioms min_scale_entry

end RelaxedCollatz.Hole35Light
