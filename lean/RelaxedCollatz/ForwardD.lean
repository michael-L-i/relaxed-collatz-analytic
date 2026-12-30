import RelaxedCollatz.Basic

/-!
# Forward paths for the maps `x ↦ 3x + D`

The relaxed system with tripling move `x ↦ 3x + D` (any `x`) and halving `x ↦ x / 2` (even `x`).
For `D = 1` this is the relation `Fwd` of `RelaxedCollatz.Forward` (with the same constructors).

## Main definitions

* `FwdD D n m`: `m` is reached from `n`.
* `Stuck D n`: no forward path from `n` goes below `n`.
* `Cls D x y`: `y ≡ 2^a 3^b x (mod D)` for some `a, b` (the `⟨2,3⟩`-class of `x` mod `D`).
* `IsClassMin D n`: `n` is the least positive element of its class.
* `GC D`: every stuck number is the least positive element of its class.
-/

namespace RelaxedCollatz

/-- Relaxed forward reachability for `x ↦ 3x + D` (any `x`), `x ↦ x/2` (even `x`). -/
inductive FwdD (D : ℕ) : ℕ → ℕ → Prop
  | refl (n : ℕ) : FwdD D n n
  | triple {n m : ℕ} : FwdD D (3 * n + D) m → FwdD D n m
  | half {n m : ℕ} : n % 2 = 0 → FwdD D (n / 2) m → FwdD D n m

theorem FwdD.trans {D a b c : ℕ} (h1 : FwdD D a b) (h2 : FwdD D b c) : FwdD D a c := by
  induction h1 with
  | refl => exact h2
  | triple _ ih => exact FwdD.triple (ih h2)
  | half he _ ih => exact FwdD.half he (ih h2)

theorem FwdD.pos {D n m : ℕ} (h : FwdD D n m) : 0 < n → 0 < m := by
  induction h with
  | refl => exact id
  | triple _ ih => intro _; exact ih (by omega)
  | half he _ ih => intro hn; exact ih (by omega)

/-- `2^d y` halves down to `y`. -/
theorem fwdD_two_pow_mul (D y : ℕ) : ∀ d : ℕ, FwdD D (2 ^ d * y) y
  | 0 => by simpa using FwdD.refl y
  | d + 1 => by
    refine FwdD.half
      (by rw [pow_succ, mul_comm (2 ^ d) 2, mul_assoc]; exact Nat.mul_mod_right 2 _) ?_
    have : 2 ^ (d + 1) * y / 2 = 2 ^ d * y := by
      rw [pow_succ, mul_comm (2 ^ d) 2, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [this]; exact fwdD_two_pow_mul D y d

/-- `n` is stuck for `3x + D`: no relaxed path from `n` goes below `n`. -/
def Stuck (D n : ℕ) : Prop := ∀ y, FwdD D n y → n ≤ y

/-- `y` is in the `⟨2,3⟩`-class of `x` modulo `D`. -/
def Cls (D x y : ℕ) : Prop := ∃ a b : ℕ, (D : ℤ) ∣ (y : ℤ) - 2 ^ a * 3 ^ b * (x : ℤ)

/-- `n` is the least positive element of its class. -/
def IsClassMin (D n : ℕ) : Prop := 0 < n ∧ ∀ m, 0 < m → Cls D n m → n ≤ m

/-- **Generalized conjecture** for the relaxed `3x+D` system: every stuck number is the least
positive element of its `⟨2,3⟩`-class mod `D`. -/
def GC (D : ℕ) : Prop := ∀ n, 0 < n → Stuck D n → IsClassMin D n

/-! ## Arithmetic of `D` prime to `6` -/

namespace CoprimeSix

section Arith

set_option linter.unusedSectionVars false

variable {D : ℕ} (hD : Nat.Coprime D 6)
include hD

theorem cop2 : Nat.Coprime 2 D :=
  (Nat.Coprime.coprime_dvd_right (by norm_num : 2 ∣ 6) hD).symm

theorem cop3 : Nat.Coprime 3 D :=
  (Nat.Coprime.coprime_dvd_right (by norm_num : 3 ∣ 6) hD).symm

theorem D_pos : 0 < D := by
  rcases Nat.eq_zero_or_pos D with h | h
  · subst h; simp at hD
  · exact h

theorem D_odd : D % 2 = 1 := by
  have : Nat.Coprime 2 D := cop2 hD
  rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two] at this
  omega

theorem D_not_three : ¬ 3 ∣ D := by
  have : Nat.Coprime 3 D := cop3 hD
  rwa [Nat.Prime.coprime_iff_not_dvd Nat.prime_three] at this

theorem dvd_pow_totient_sub (b : ℕ) (hb : Nat.Coprime b D) (k : ℕ) :
    (D : ℤ) ∣ (b : ℤ) ^ (Nat.totient D * k) - 1 := by
  have h1 : (D : ℤ) ∣ (b : ℤ) ^ (Nat.totient D) - 1 := by
    have := (Nat.ModEq.pow_totient hb).symm.dvd
    push_cast at this
    exact this
  have h2 := sub_dvd_pow_sub_pow ((b : ℤ) ^ (Nat.totient D)) 1 k
  rw [one_pow, ← pow_mul] at h2
  exact h1.trans h2

theorem totient_pos' : 1 ≤ Nat.totient D := Nat.totient_pos.mpr (D_pos hD)

end Arith

end CoprimeSix

/-! ## The class invariant -/

theorem cls_refl (D x : ℕ) : Cls D x x := ⟨0, 0, by simp⟩

theorem cls_trans {D x y z : ℕ} (h1 : Cls D x y) (h2 : Cls D y z) : Cls D x z := by
  obtain ⟨a, b, hab⟩ := h1
  obtain ⟨c, d, hcd⟩ := h2
  refine ⟨a + c, b + d, ?_⟩
  have : (z : ℤ) - 2 ^ (a + c) * 3 ^ (b + d) * x
      = ((z : ℤ) - 2 ^ c * 3 ^ d * y) + 2 ^ c * 3 ^ d * ((y : ℤ) - 2 ^ a * 3 ^ b * x) := by
    rw [pow_add, pow_add]; ring
  rw [this]; exact dvd_add hcd (Dvd.dvd.mul_left hab _)

theorem cls_symm {D x y : ℕ} (hD : Nat.Coprime D 6) (h : Cls D x y) : Cls D y x := by
  obtain ⟨a, b, hab⟩ := h
  obtain ⟨Q, hQ⟩ : ∃ Q, Nat.totient D = Q + 1 :=
    ⟨Nat.totient D - 1, by have := CoprimeSix.totient_pos' hD; omega⟩
  refine ⟨a * Q, b * Q, ?_⟩
  have h2 := CoprimeSix.dvd_pow_totient_sub hD 2 (CoprimeSix.cop2 hD) a
  have h3 := CoprimeSix.dvd_pow_totient_sub hD 3 (CoprimeSix.cop3 hD) b
  rw [hQ] at h2 h3
  push_cast at h2 h3
  have : (x : ℤ) - 2 ^ (a * Q) * 3 ^ (b * Q) * y
      = -(2 ^ (a * Q) * 3 ^ (b * Q)) * ((y : ℤ) - 2 ^ a * 3 ^ b * x)
        - (((2 : ℤ) ^ ((Q + 1) * a) - 1) * 3 ^ ((Q + 1) * b) + ((3 : ℤ) ^ ((Q + 1) * b) - 1)) * x := by
    ring
  rw [this]
  exact dvd_sub (Dvd.dvd.mul_left hab _)
    (Dvd.dvd.mul_right (dvd_add (Dvd.dvd.mul_right h2 _) h3) _)

/-- **Class invariant.** Every relaxed `3x+D` path stays in the `⟨2,3⟩`-class mod `D`. -/
theorem fwdD_cls {D : ℕ} (hD : Nat.Coprime D 6) {x y : ℕ} (h : FwdD D x y) : Cls D x y := by
  induction h with
  | refl n => exact cls_refl D n
  | @triple n m _ ih =>
    refine cls_trans ⟨0, 1, ?_⟩ ih
    exact ⟨1, by push_cast; ring⟩
  | @half n m he _ ih =>
    refine cls_trans ?_ ih
    -- `n/2 ≡ 2^(P-1) n`
    set P := Nat.totient D
    have hP := CoprimeSix.totient_pos' hD
    refine ⟨P - 1, 0, ?_⟩
    have h2 := CoprimeSix.dvd_pow_totient_sub hD 2 (CoprimeSix.cop2 hD) 1
    push_cast at h2
    have hn : (n : ℤ) = 2 * ((n / 2 : ℕ) : ℤ) := by omega
    have e : (2 : ℤ) ^ (P * 1) = 2 ^ (P - 1) * 2 := by
      rw [← pow_succ]; congr 1; omega
    have : ((n / 2 : ℕ) : ℤ) - 2 ^ (P - 1) * 3 ^ 0 * n
        = -(((2 : ℤ) ^ (P * 1) - 1) * ((n / 2 : ℕ) : ℤ)) := by
      rw [hn, e]; ring
    rw [this]; exact (Dvd.dvd.mul_right h2 _).neg_right

/-- Multiples of `3` in a `3x + D` cloud (`3 ∤ D`) are reached only by halvings. -/
theorem fwdD_dvd_three {D : ℕ} (hD3 : ¬ 3 ∣ D) {a b : ℕ} (h : FwdD D a b) (hb : 3 ∣ b) :
    ∃ k, a = 2 ^ k * b := by
  induction h with
  | refl => exact ⟨0, by simp⟩
  | @triple n m _ ih =>
    obtain ⟨k, hk⟩ := ih hb
    exfalso
    have : 3 ∣ 3 * n + D := by rw [hk]; exact Dvd.dvd.mul_left hb _
    exact hD3 ((Nat.dvd_add_right (Dvd.intro n rfl)).mp this)
  | @half n m he _ ih =>
    obtain ⟨k, hk⟩ := ih hb
    have hn : n = 2 * (n / 2) := by omega
    exact ⟨k + 1, by rw [hn, hk]; ring⟩

end RelaxedCollatz
