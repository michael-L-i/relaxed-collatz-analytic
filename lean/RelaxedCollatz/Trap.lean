import RelaxedCollatz.Forward

/-!
# Traps

A *trap* is a non-empty set of positive integers, avoiding `1`, closed under the forward moves
`x ↦ 3x + 1` and `x ↦ x / 2` (even `x`).  The unreachable numbers form a trap whenever coverage
fails, and a trap contains no reachable number, so coverage is equivalent to the non-existence
of traps (`relaxedCoverage_iff_no_trap`).
-/

namespace RelaxedCollatz

/-- A trap: non-empty, positive, avoids `1`, closed under both forward moves. -/
structure IsTrap (V : Set ℕ) : Prop where
  nonempty : V.Nonempty
  pos : ∀ x ∈ V, 0 < x
  one_not : 1 ∉ V
  triple : ∀ x ∈ V, 3 * x + 1 ∈ V
  half : ∀ x ∈ V, x % 2 = 0 → x / 2 ∈ V

/-- A trap is closed under forward paths. -/
theorem IsTrap.fwd {V : Set ℕ} (hV : IsTrap V) {x y : ℕ} (h : Fwd x y) : x ∈ V → y ∈ V := by
  induction h with
  | refl => exact id
  | triple _ ih => intro hx; exact ih (hV.triple _ hx)
  | half he _ ih => intro hx; exact ih (hV.half _ hx he)

theorem IsTrap.not_reach {V : Set ℕ} (hV : IsTrap V) {x : ℕ} (hx : x ∈ V) : ¬ Reach x :=
  fun hr => hV.one_not (hV.fwd (fwd_one_of_reach hr) hx)

theorem IsTrap.two_pow_not {V : Set ℕ} (hV : IsTrap V) (a : ℕ) : 2 ^ a ∉ V :=
  fun h => hV.not_reach h (reach_two_pow a)

/-- Complement closed under doubling. -/
theorem IsTrap.double_not {V : Set ℕ} (hV : IsTrap V) {x : ℕ} (hx : x ∉ V) : 2 * x ∉ V := by
  intro h
  apply hx
  have := hV.half _ h (by omega)
  rwa [Nat.mul_div_cancel_left x (by norm_num)] at this

/-- Complement closed under `E`. -/
theorem IsTrap.third_not {V : Set ℕ} (hV : IsTrap V) {x : ℕ} (hx : 3 * x + 1 ∉ V) : x ∉ V :=
  fun h => hx (hV.triple _ h)

/-- The unreachable positive integers. -/
def Unreach : Set ℕ := {x | 0 < x ∧ ¬ Reach x}

/-- If coverage fails, the unreachable numbers form a trap. -/
theorem unreach_trap (h : ¬ RelaxedCoverage) : IsTrap Unreach := by
  unfold RelaxedCoverage at h
  push Not at h
  obtain ⟨n, hn, hnr⟩ := h
  refine ⟨⟨n, hn, hnr⟩, fun x hx => hx.1, fun h1 => h1.2 Reach.one, ?_, ?_⟩
  · intro x hx
    exact ⟨by omega, fun hr => hx.2 (Reach.third hx.1 hr)⟩
  · intro x hx he
    refine ⟨by have := hx.1; omega, fun hr => hx.2 (Reach.of_half he hr)⟩

/-- **Coverage iff there is no trap.** -/
theorem relaxedCoverage_iff_no_trap : RelaxedCoverage ↔ ∀ V : Set ℕ, ¬ IsTrap V := by
  constructor
  · intro hc V hV
    obtain ⟨x, hx⟩ := hV.nonempty
    exact hV.not_reach hx (hc x (hV.pos x hx))
  · intro h
    by_contra hc
    exact h _ (unreach_trap hc)

/-- Membership in the complement of `Unreach` is reachability (for `x > 0`). -/
theorem not_unreach_iff {x : ℕ} (hx : 0 < x) : x ∉ Unreach ↔ Reach x := by
  simp only [Unreach, Set.mem_ofPred_eq, not_and, not_not]
  exact ⟨fun h => h hx, fun h _ => h⟩

/-- Powers of two return to the class of `2^e` modulo `M = 2^e * M'` (`M'` odd). -/
theorem two_pow_return (M : ℕ) (hM : 0 < M) :
    ∃ e ℓ, 0 < ℓ ∧ ∀ i, 2 ^ (e + i * ℓ) ≡ 2 ^ e [MOD M] := by
  obtain ⟨e, M', hodd, hMe⟩ := Nat.exists_eq_two_pow_mul_odd hM.ne'
  have hcop : Nat.Coprime 2 M' := (Nat.coprime_two_left).2 hodd
  have hM'pos : 0 < M' := by rcases hodd with ⟨k, hk⟩; omega
  refine ⟨e, M'.totient, Nat.totient_pos.2 hM'pos, fun i => ?_⟩
  have h1 : (2 ^ M'.totient) ^ i ≡ 1 ^ i [MOD M'] := (Nat.ModEq.pow_totient hcop).pow i
  rw [one_pow] at h1
  have h2 := Nat.ModEq.mul_left' (2 ^ e) h1
  rw [mul_one, ← hMe, ← pow_mul, ← pow_add, mul_comm M'.totient i] at h2
  exact h2

/-- A set closed under `x ↦ x + M` above `B` contains the progression `y + M k`. -/
theorem IsTrap.add_mul_mem {V : Set ℕ} {M B : ℕ} (h : ∀ x ∈ V, B ≤ x → x + M ∈ V)
    {y : ℕ} (hy : y ∈ V) (hyB : B ≤ y) : ∀ k, y + M * k ∈ V := by
  intro k
  induction k with
  | zero => simpa using hy
  | succ k ih =>
    have := h _ ih (by nlinarith)
    rwa [show y + M * (k + 1) = y + M * k + M by ring]

end RelaxedCollatz
