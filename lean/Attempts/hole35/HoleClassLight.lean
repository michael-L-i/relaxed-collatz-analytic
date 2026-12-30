import Attempts.hole35.LemmaTBridgeLight
import Attempts.hole35.CellLteLight

/-!
# Track `hole35`, round 113 (A640): coverage of the class `5 mod 8` from a CLASSIFICATION of window holes

`HoleClass m`: every `X ≡ 0 (mod 4)`, `3 ∤ X`, `2·3^m < X < (7/2)·3^m` lies in `F_m` or has the form `8·3^(m−1) + 2^i`.
(No translation branch.  COMPUTED: exhaustive for m ≤ 16 the window holes are exactly 68872 (m = 9), 603464 (m = 11),
148345688 (m = 16), all of this form; prediction confirmed at m = 13, 14, 15 (none) and 16 (exactly one).)

* `steps_of_holeClass` : `HoleClass m` for all `m ≥ m0` ⟹ every `N ≡ 5 (mod 8)` reaches `1`.
  Proof: take the class-five cell of `cell_core` at a level `m ≫ log N`.  If its `D1` were `8·3^(m−1) + 2^i`, then
  `2^h − 2^(i+1) = 3^(m−1)·(67 + 81N)`, so `3^(m−1) ∣ 2^(h−i−1) − 1` and `2·3^(m−2) ≤ h` (`order_two`), contradicting
  `2^h < (9N+8)·3^(m+1)`.  So `D1 ∈ F_m` and the fork gives the walk.
With `relaxedCoverage_of_class23` (library, J = 3, K = 0, t = 5) this gives the relaxed conjecture.  `HoleClass` is OPEN.
-/

namespace RelaxedCollatz.Hole35Light

def HoleClass (m : ℕ) : Prop :=
  ∀ X : ℕ, X % 4 = 0 → X % 3 ≠ 0 → 2 * 3 ^ m < X → 2 * X < 7 * 3 ^ m →
    InFL m X ∨ ∃ i, X = 8 * 3 ^ (m - 1) + 2 ^ i

theorem lt_pow_self' (b : ℕ) (hb : 2 ≤ b) : ∀ j : ℕ, j < b ^ j
  | 0 => by simp
  | j + 1 => by
    have ih := lt_pow_self' b hb j
    rw [pow_succ]; nlinarith

theorem growth_hole (N v : ℕ) (hv : 9 * N + 8 ≤ v) (hv2 : 2 ≤ v) :
    (9 * N + 8) * (3 * 3 ^ (v + 2)) ≤ 2 ^ (2 * 3 ^ v) := by
  have h1 : 9 * N + 8 ≤ 2 ^ v := le_of_lt (lt_of_le_of_lt hv (lt_pow_self' 2 le_rfl v))
  have h2 : 3 * 3 ^ (v + 2) ≤ 2 ^ (2 * v + 6) := by
    have e : 3 * 3 ^ (v + 2) = 3 ^ (v + 3) := by rw [pow_succ 3 (v + 2)]; ring
    have e2 : 2 ^ (2 * v + 6) = 4 ^ (v + 3) := by
      rw [show 2 * v + 6 = 2 * (v + 3) by ring, pow_mul]; norm_num
    rw [e, e2]; exact Nat.pow_le_pow_left (by norm_num) _
  have h3 : 3 * v + 6 ≤ 2 * 3 ^ v := by
    obtain ⟨w, rfl⟩ : ∃ w, v = w + 2 := ⟨v - 2, by omega⟩
    have := lt_pow_self' 3 (by norm_num) w
    have e : 3 ^ (w + 2) = 9 * 3 ^ w := by rw [pow_add]; ring
    rw [e]; omega
  calc (9 * N + 8) * (3 * 3 ^ (v + 2)) ≤ 2 ^ v * 2 ^ (2 * v + 6) := Nat.mul_le_mul h1 h2
    _ = 2 ^ (3 * v + 6) := by rw [← pow_add]; ring_nf
    _ ≤ 2 ^ (2 * 3 ^ v) := Nat.pow_le_pow_right (by norm_num) h3

theorem steps_of_holeClass (m0 : ℕ) (hK : ∀ m, m0 ≤ m → HoleClass m) (N : ℕ) (hN : N % 8 = 5) :
    ∃ k H, Steps N 1 k H := by
  obtain ⟨m, h, D1, hm, hhi, h4, h3, hlo, hhi1, heq, hfin⟩ := cell_core N (m0 + 9 * N + 13) hN
  apply hfin
  rcases hK m (by omega) D1 h4 h3 hlo hhi1 with hin | ⟨i, hi⟩
  · exact Or.inl hin
  · exfalso
    obtain ⟨v, rfl⟩ : ∃ v, m = v + 2 := ⟨m - 2, by omega⟩
    have hhv : h < 2 * 3 ^ v := by
      have : 2 ^ h < 2 ^ (2 * 3 ^ v) := lt_of_lt_of_le hhi (growth_hole N v (by omega) (by omega))
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
    rw [show v + 2 - 1 = v + 1 by omega] at hi
    have h3v : 3 ^ (v + 2) = 3 * 3 ^ (v + 1) := by rw [pow_succ]; ring
    have hid : 2 ^ h = 2 ^ (i + 1) + 3 ^ (v + 1) * (16 + 3 * (17 + 27 * N)) := by
      rw [← heq, hi, h3v, pow_succ]; ring
    have hR : 0 < 3 ^ (v + 1) * (16 + 3 * (17 + 27 * N)) := by positivity
    have hlt : 2 ^ (i + 1) < 2 ^ h := by rw [hid]; omega
    have hih : i + 1 < h := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt
    obtain ⟨e, rfl⟩ : ∃ e, h = i + 1 + e := ⟨h - (i + 1), by omega⟩
    have he1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    have h2 : 2 ^ (i + 1) * (2 ^ e - 1) = 3 ^ (v + 1) * (16 + 3 * (17 + 27 * N)) := by
      rw [Nat.mul_sub, mul_one, ← pow_add]; omega
    have hcop : Nat.Coprime (3 ^ (v + 1)) (2 ^ (i + 1)) := Nat.Coprime.pow _ _ (by decide)
    have hdiv : 3 ^ (v + 1) ∣ 2 ^ e - 1 := hcop.dvd_of_dvd_mul_left (Dvd.intro _ h2.symm)
    have hord := order_two v e hdiv
    have hepos : 0 < e := by omega
    have := Nat.le_of_dvd hepos hord
    omega

theorem reach_of_holeClass (m0 : ℕ) (hK : ∀ m, m0 ≤ m → HoleClass m) (N : ℕ) (hN : N % 8 = 5) : Reach N := by
  obtain ⟨k, H, hs⟩ := steps_of_holeClass m0 hK N hN
  exact reach_of_steps hs (by omega) Reach.one

#print axioms steps_of_holeClass
#print axioms reach_of_holeClass

end RelaxedCollatz.Hole35Light
