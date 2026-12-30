import RelaxedCollatz.Forward

/-!
# Integer forward paths with move counts

`ZP n m a h` is a relaxed forward path on `ℤ` from `n` to `m` using `a` triplings
(`x ↦ 3x + 1`) and `h` halvings (`2k ↦ k`).  Working on `ℤ` lets the tracks follow negative
"shadow" paths (e.g. the cycle `-1 → -2 → -1`).

## Main statements

* `zp_of_fwd`: a forward path on `ℕ` is an integer path with some counts.
* `reach_of_zp`, `reach_iff_zp`: reachability through integer paths.
* `ZP.split`: split a path at its `k`-th halving.
-/

namespace RelaxedCollatz

/-- `ZP n m a h`: relaxed forward path on `ℤ` from `n` to `m` with `a` triplings, `h` halvings. -/
inductive ZP : ℤ → ℤ → ℕ → ℕ → Prop
  | refl (n : ℤ) : ZP n n 0 0
  | triple {n m : ℤ} {a h : ℕ} : ZP (3 * n + 1) m a h → ZP n m (a + 1) h
  | half {k m : ℤ} {a h : ℕ} : ZP k m a h → ZP (2 * k) m a (h + 1)

theorem ZP.trans {n m p : ℤ} {a h a' h' : ℕ} (h1 : ZP n m a h) (h2 : ZP m p a' h') :
    ZP n p (a + a') (h + h') := by
  induction h1 with
  | refl => simpa using h2
  | @triple n m a h _ ih =>
    have e : a + 1 + a' = (a + a') + 1 := by omega
    rw [e]; exact ZP.triple (ih h2)
  | @half k m a h _ ih =>
    have e : h + 1 + h' = (h + h') + 1 := by omega
    rw [e]; exact ZP.half (ih h2)

/-- Split a path at its `k`-th halving. -/
theorem ZP.split {n m : ℤ} {a h : ℕ} (hp : ZP n m a h) :
    ∀ k, k ≤ h → ∃ x : ℤ, ∃ a1 a2 : ℕ, ZP n x a1 k ∧ ZP x m a2 (h - k) := by
  induction hp with
  | refl n =>
    intro k hk
    obtain rfl : k = 0 := by omega
    exact ⟨n, 0, 0, ZP.refl n, ZP.refl n⟩
  | @triple n m a h hp' ih =>
    intro k hk
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; exact ⟨n, 0, a + 1, ZP.refl n, by simpa using ZP.triple hp'⟩
    · obtain ⟨x, a1, a2, h1, h2⟩ := ih k hk
      exact ⟨x, a1 + 1, a2, ZP.triple h1, h2⟩
  | @half j m a h hp' ih =>
    intro k hk
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; exact ⟨2 * j, 0, a, ZP.refl _, by simpa using ZP.half hp'⟩
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain ⟨x, a1, a2, h1, h2⟩ := ih k' (by omega)
      exact ⟨x, a1, a2, ZP.half h1, by simpa using h2⟩

/-- Integer paths preserve positivity. -/
theorem ZP.pos {n m : ℤ} {a h : ℕ} (hp : ZP n m a h) : 0 < n → 0 < m := by
  induction hp with
  | refl => exact id
  | triple _ ih => intro hn; exact ih (by omega)
  | half _ ih => intro hn; exact ih (by omega)

/-- A path from a negative integer stays negative. -/
theorem zp_neg {u v : ℤ} {p q : ℕ} (hs : ZP u v p q) : u < 0 → v < 0 := by
  induction hs with
  | refl => exact id
  | triple _ ih => intro hu; exact ih (by omega)
  | half _ ih => intro hu; exact ih (by omega)

/-- Every natural forward path is an integer path with some counts. -/
theorem zp_of_fwd {n m : ℕ} (h : Fwd n m) : ∃ a k, ZP (n : ℤ) (m : ℤ) a k := by
  induction h with
  | refl n => exact ⟨0, 0, ZP.refl _⟩
  | @triple n m _ ih =>
    obtain ⟨a, k, hz⟩ := ih
    refine ⟨a + 1, k, ZP.triple ?_⟩
    push_cast at hz; exact hz
  | @half n m he _ ih =>
    obtain ⟨a, k, hz⟩ := ih
    refine ⟨a, k + 1, ?_⟩
    have e : (n : ℤ) = 2 * ((n / 2 : ℕ) : ℤ) := by omega
    rw [e]; exact ZP.half hz

/-- Along a path from a positive integer everything stays positive, and reachability of the
end point gives reachability of the start. -/
theorem zp_reach_aux {n m : ℤ} {a h : ℕ} (hp : ZP n m a h) :
    0 < n → 0 < m ∧ (Reach m.toNat → Reach n.toNat) := by
  induction hp with
  | refl => exact fun hn => ⟨hn, id⟩
  | @triple n m a h _ ih =>
    intro hn
    obtain ⟨hm, hr⟩ := ih (by omega)
    refine ⟨hm, fun hR => ?_⟩
    have e : (3 * n + 1).toNat = 3 * n.toNat + 1 := by omega
    have := hr hR
    rw [e] at this
    exact Reach.third (by omega) this
  | @half k m a h _ ih =>
    intro hn
    obtain ⟨hm, hr⟩ := ih (by omega)
    refine ⟨hm, fun hR => ?_⟩
    have e : (2 * k).toNat = 2 * k.toNat := by omega
    rw [e]; exact Reach.double (hr hR)

/-- Reachability is inherited backwards along integer paths between positive integers. -/
theorem reach_of_zp {n m : ℕ} {a h : ℕ} (hp : ZP (n : ℤ) (m : ℤ) a h) (hn : 0 < n)
    (hm : Reach m) : Reach n := by
  have := (zp_reach_aux hp (by exact_mod_cast hn)).2
  simpa using this (by simpa using hm)

/-- `Reach n ↔` an integer path from `n` to `1` (for `n > 0`). -/
theorem reach_iff_zp (n : ℕ) (hn : 0 < n) : Reach n ↔ ∃ a h, ZP (n : ℤ) 1 a h := by
  constructor
  · intro hr
    obtain ⟨a, h, hz⟩ := zp_of_fwd (fwd_one_of_reach hr)
    exact ⟨a, h, by simpa using hz⟩
  · rintro ⟨a, h, hz⟩
    have := (zp_reach_aux hz (by exact_mod_cast hn)).2 (by simpa using Reach.one)
    simpa using this

/-- **Rigidity (shadow path).** If `n ≡ t (mod 2^k)`, a path from `n` with `h ≤ k` halvings is
mirrored by the same word on `t`: both satisfy `2^h · end = 3^a · start + c` with one common
staircase constant `c`, and `2c ≥ 3^a - 1`.  Negative `t` stays negative. -/
theorem shadow_path {n m : ℤ} {a h : ℕ} (hp : ZP n m a h) :
    ∀ (k : ℕ) (t : ℤ), h ≤ k → (2 : ℤ) ^ k ∣ n - t →
      ∃ t' c : ℤ, (t < 0 → t' < 0) ∧ 2 ^ h * m = 3 ^ a * n + c ∧
        2 ^ h * t' = 3 ^ a * t + c ∧ 3 ^ a - 1 ≤ 2 * c := by
  induction hp with
  | refl n =>
    intro k t _ _
    exact ⟨t, 0, id, by simp, by simp, by simp⟩
  | @triple n m a h _ ih =>
    intro k t hk hd
    have hd' : (2 : ℤ) ^ k ∣ (3 * n + 1) - (3 * t + 1) := by
      have : (3 * n + 1) - (3 * t + 1) = 3 * (n - t) := by ring
      rw [this]; exact Dvd.dvd.mul_left hd 3
    obtain ⟨t', c, hneg, h1, h2, h3⟩ := ih k (3 * t + 1) hk hd'
    refine ⟨t', 3 ^ a + c, fun ht => hneg (by omega), ?_, ?_, ?_⟩
    · rw [h1, pow_succ]; ring
    · rw [h2, pow_succ]; ring
    · rw [pow_succ]; linarith
  | @half j m a h _ ih =>
    intro k t hk hd
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h2t : (2 : ℤ) ∣ t := by
      have h2 : (2 : ℤ) ∣ 2 * j - t := (dvd_pow_self 2 (by omega)).trans hd
      omega
    obtain ⟨s, rfl⟩ := h2t
    have hd' : (2 : ℤ) ^ k' ∣ j - s := by
      have e : 2 * j - 2 * s = 2 * (j - s) := by ring
      rw [e, pow_succ, mul_comm (2 ^ k') 2] at hd
      exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hd
    obtain ⟨t', c, hneg, h1, h2, h3⟩ := ih k' s (by omega) hd'
    have h3a : (1 : ℤ) ≤ 3 ^ a := one_le_pow₀ (by norm_num)
    refine ⟨t', 2 * c, fun ht => hneg (by omega), ?_, ?_, ?_⟩
    · rw [pow_succ]; linear_combination 2 * h1
    · rw [pow_succ]; linear_combination 2 * h2
    · linarith

end RelaxedCollatz
