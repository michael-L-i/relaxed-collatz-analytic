import Attempts.hole35.StairShiftLight

/-!
# Track `hole35`, round 450 (ledger A974): every staircase is a relaxed 3x − 1 cycle through a power of two

Paper: notes §2021–§2024.  `RR x y t h` : a path of the relaxed game `x ↦ 3x − 1` (always), `x ↦ x/2` (even `x`) from `x`
to `y` with `t` triplings and `h` halvings.

* `RR_trans`, `RR_halves` : composition, and `n` halvings of a multiple of `2^n`.
* `stair_path` : for nonincreasing `h :: t` with `2^x ∣ u` (`x` digit) and `3^|e|·v = u + cOf e`, there is `L ≤ h` with
  `2^L ∣ v` and `RR (v/2^L) (u/2^h) |e| (h − L)` (the u-sequence read as relaxed moves).
* `stair_cycle` : **a staircase `cOf e = q·(3^k − 2^j)` (digits `≤ j`, `|e| = k ≥ 1`) gives a relaxed 3x − 1 cycle
  `RR q q k j` through `q`** — exactly `k` triplings and `j` halvings.  With `q = 2^s` this is the A973 form of SHARP-HIT.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

inductive RR : Nat → Nat → Nat → Nat → Prop
  | refl (x : Nat) : RR x x 0 0
  | trip {x y t h : Nat} : 1 ≤ x → RR (3 * x - 1) y t h → RR x y (t + 1) h
  | half {x y t h : Nat} : x % 2 = 0 → RR (x / 2) y t h → RR x y t (h + 1)

theorem RR_trans {x y z t h t' h' : Nat} (h1 : RR x y t h) (h2 : RR y z t' h') : RR x z (t + t') (h + h') := by
  induction h1 with
  | refl => simpa using h2
  | trip hx _ ih => have := RR.trip hx (ih h2); rwa [show _ + 1 + t' = _ + t' + 1 by ring]
  | half he _ ih => have := RR.half he (ih h2); rwa [show _ + 1 + h' = _ + h' + 1 by ring]

theorem RR_halves : ∀ n m : Nat, RR (2 ^ n * m) m 0 n := by
  intro n
  induction n with
  | zero => intro m; simpa using RR.refl m
  | succ n ih =>
    intro m
    have hx : 2 ^ (n + 1) * m = 2 * (2 ^ n * m) := by rw [Nat.pow_succ]; ring
    rw [hx]
    refine RR.half (by simp [Nat.mul_mod_right]) ?_
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    exact ih m

theorem stair_path : ∀ (t : List Nat) (h u v : Nat), (h :: t).Pairwise (· ≥ ·) → 0 < u →
    (∀ x ∈ h :: t, 2 ^ x ∣ u) → 3 ^ (h :: t).length * v = u + cOf (h :: t) →
    ∃ L, L ≤ h ∧ ∃ a, v = 2 ^ L * a ∧ ∃ b, u = 2 ^ h * b ∧ RR a b (h :: t).length (h - L) := by
  intro t
  induction t with
  | nil =>
    intro h u v _ hu hd heq
    obtain ⟨b, rfl⟩ := hd h (by simp)
    have hl : ([h] : List Nat).length = 1 := rfl
    have hc : cOf [h] = 2 ^ h := by simp [cOf]
    rw [hl, hc, pow_one] at heq
    have h3 : 3 ∣ b + 1 := by
      have hco : Nat.Coprime 3 (2 ^ h) := Nat.Coprime.pow_right h (by decide)
      exact hco.dvd_of_dvd_mul_left ⟨v, by rw [Nat.mul_add, mul_one]; omega⟩
    obtain ⟨a, ha⟩ := h3
    have e2 : 2 ^ h * b + 2 ^ h = 3 * (2 ^ h * a) := by
      calc 2 ^ h * b + 2 ^ h = 2 ^ h * (b + 1) := by ring
        _ = 2 ^ h * (3 * a) := by rw [ha]
        _ = 3 * (2 ^ h * a) := by ring
    have hv : v = 2 ^ h * a := by omega
    have hb : 1 ≤ b := by
      rcases Nat.eq_zero_or_pos b with h0 | h0
      · subst h0; simp at hu
      · exact h0
    refine ⟨h, le_rfl, a, hv, b, rfl, ?_⟩
    rw [hl, Nat.sub_self]
    exact RR.trip (by omega) (by rw [show 3 * a - 1 = b by omega]; exact RR.refl b)
  | cons h' t' ih =>
    intro h u v hp hu hd heq
    rw [List.pairwise_cons] at hp
    obtain ⟨hht, hpt⟩ := hp
    have hhh : h' ≤ h := hht h' (by simp)
    obtain ⟨b, rfl⟩ := hd h (by simp)
    have hl : (h :: h' :: t').length = (h' :: t').length + 1 := rfl
    have hc : cOf (h :: h' :: t') = 3 * cOf (h' :: t') + 2 ^ h := rfl
    rw [hl, hc, Nat.pow_succ, show 3 ^ (h' :: t').length * 3 * v = 3 * (3 ^ (h' :: t').length * v) by ring] at heq
    set C := cOf (h' :: t') with hC
    set A := 3 ^ (h' :: t').length * v with hA
    have hsum : 3 ∣ (2 ^ h * b + 2 ^ h) + 3 * C := ⟨A, by omega⟩
    have h3' : 3 ∣ 2 ^ h * b + 2 ^ h := (Nat.dvd_add_left (dvd_mul_right 3 C)).mp hsum
    have h3 : 3 ∣ b + 1 := by
      have hco : Nat.Coprime 3 (2 ^ h) := Nat.Coprime.pow_right h (by decide)
      exact hco.dvd_of_dvd_mul_left (by rw [Nat.mul_add, mul_one]; exact h3')
    obtain ⟨a, ha⟩ := h3
    have e2 : 2 ^ h * b + 2 ^ h = 3 * (2 ^ h * a) := by
      calc 2 ^ h * b + 2 ^ h = 2 ^ h * (b + 1) := by ring
        _ = 2 ^ h * (3 * a) := by rw [ha]
        _ = 3 * (2 ^ h * a) := by ring
    have heq' : 3 ^ (h' :: t').length * v = 2 ^ h * a + cOf (h' :: t') := by omega
    have hp2 : 0 < 2 ^ h := Nat.two_pow_pos h
    have hb : 1 ≤ b := by
      rcases Nat.eq_zero_or_pos b with h0 | h0
      · subst h0; simp at hu
      · exact h0
    have ha1 : 1 ≤ a := by omega
    have hd' : ∀ x ∈ h' :: t', 2 ^ x ∣ 2 ^ h * a := fun x hx =>
      Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 (hht x hx)) a
    obtain ⟨L, hL, a0, hv, b0, hb0, hR⟩ := ih h' (2 ^ h * a) v hpt (Nat.mul_pos hp2 ha1) hd' heq'
    have hb0' : b0 = 2 ^ (h - h') * a := by
      have e : 2 ^ h = 2 ^ h' * 2 ^ (h - h') := by rw [← Nat.pow_add]; congr 1; omega
      rw [e, mul_assoc] at hb0
      exact (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos h') hb0).symm
    have hhalf := RR_halves (h - h') a
    rw [← hb0'] at hhalf
    have htrip : RR a b 1 0 := RR.trip ha1 (by rw [show 3 * a - 1 = b by omega]; exact RR.refl b)
    refine ⟨L, by omega, a0, hv, b, rfl, ?_⟩
    have := RR_trans (RR_trans hR hhalf) htrip
    rw [hl]
    rwa [show (h' :: t').length + 0 + 1 = (h' :: t').length + 1 by ring,
      show h' - L + (h - h') + 0 = h - L by omega] at this

/-- **Every staircase is a relaxed 3x − 1 cycle with `k` triplings and `j` halvings.** -/
theorem stair_cycle {e : List Nat} {j k q : Nat} (hp : e.Pairwise (· ≥ ·)) (hlen : e.length = k) (hk : 1 ≤ k)
    (hcap : ∀ x ∈ e, x ≤ j) (hq0 : 0 < q) (hjk : 2 ^ j ≤ 3 ^ k) (hq : cOf e = q * (3 ^ k - 2 ^ j)) :
    RR q q k j := by
  obtain ⟨h, t, rfl⟩ : ∃ h t, e = h :: t := by
    cases e with
    | nil => simp at hlen; omega
    | cons h t => exact ⟨h, t, rfl⟩
  have heq : 3 ^ (h :: t).length * q = q * 2 ^ j + cOf (h :: t) := by
    rw [hlen, hq, Nat.mul_sub, mul_comm (3 ^ k) q]
    have : q * 2 ^ j ≤ q * 3 ^ k := Nat.mul_le_mul_left _ hjk
    omega
  have hd : ∀ x ∈ h :: t, 2 ^ x ∣ q * 2 ^ j := fun x hx => Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 (hcap x hx)) q
  obtain ⟨L, hL, a, hv, b, hb, hR⟩ := stair_path t h (q * 2 ^ j) q hp (Nat.mul_pos hq0 (Nat.two_pow_pos j)) hd heq
  have hhj : h ≤ j := hcap h (by simp)
  -- q = 2^L a : halve L times;  q·2^j = 2^h b ⇒ b = 2^(j−h) q : halve j − h times back to q
  have hb' : b = 2 ^ (j - h) * q := by
    have e : 2 ^ j = 2 ^ h * 2 ^ (j - h) := by rw [← Nat.pow_add]; congr 1; omega
    rw [e, show q * (2 ^ h * 2 ^ (j - h)) = 2 ^ h * (2 ^ (j - h) * q) by ring] at hb
    exact (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos h) hb).symm
  have h1 := RR_halves L a
  rw [← hv] at h1
  have h3 := RR_halves (j - h) q
  rw [← hb'] at h3
  have := RR_trans (RR_trans h1 hR) h3
  rw [hlen] at this
  rwa [show 0 + k + 0 = k by ring, show L + (h - L) + (j - h) = j by omega] at this

#print axioms RR_trans
#print axioms stair_path
#print axioms stair_cycle

end RelaxedCollatz.Hole35Light
