import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.GCD.Basic

/-!
# Track `hole35`, scoped attack round 55 (A582): the ancestor valuation bound for W₂ cells

A W₂ cell is `2^b = Z + 3^k * N` with `N ≥ 1`.  Its valuation chain peels `Z = 2^(L₁+1) + 3^(V₁) Z₁`,
`Z₁ = 2^(L₂+1) + 3^(V₂) Z₂`, … with `L₁ ≥ L₂ ≥ …`.  After `j` steps `Z = S + 3^W * Z_j` with `W = V₁ + … + V_j` and
`2^(L_j+1) ∣ S` (`Peel`, `Peel.spec`).

* `anc_core`       : `0 < T < 2^b`, `2^(L+1) ∣ T`, `3^W ∣ T`  ⟹  `3^W < 2^(b - L - 1)`.
* `ancestor_bound` : for a cell and any decomposition `Z = S + 3^W * Z'` with `0 < S`, `2^(L+1) ∣ S`, `L + 1 ≤ b`, `W ≤ k`:
  `3^W < 2^(b - L - 1)`.
* `ancestor_bound_peel` : the same along a valuation chain.
* `root_tail` : a centre step of a number in the block of `L` has tail `1` or `5`.
* `centre_ancestor` : if moreover the last step is a centre step (`2^L + 2 ≤ 3^V`, `V ≤ W`) then `2 * L + 1 < b`.

This file is standalone (no project imports).  Nothing here proves W₂.
-/

namespace RelaxedCollatz.Hole35Light

theorem anc_core {b L W T : ℕ} (hT : 0 < T) (hlt : T < 2 ^ b) (h2 : 2 ^ (L + 1) ∣ T) (h3 : 3 ^ W ∣ T)
    (hLb : L + 1 ≤ b) : 3 ^ W < 2 ^ (b - L - 1) := by
  have hcop : Nat.Coprime (2 ^ (L + 1)) (3 ^ W) := Nat.Coprime.pow _ _ (by decide)
  have hdvd : 2 ^ (L + 1) * 3 ^ W ∣ T := hcop.mul_dvd_of_dvd_of_dvd h2 h3
  have hle : 2 ^ (L + 1) * 3 ^ W ≤ T := Nat.le_of_dvd hT hdvd
  have hb : 2 ^ b = 2 ^ (L + 1) * 2 ^ (b - L - 1) := by
    rw [← pow_add]; congr 1; omega
  have hpos : 0 < 2 ^ (L + 1) := Nat.pos_of_ne_zero (by positivity)
  have h4 : 2 ^ (L + 1) * 3 ^ W < 2 ^ (L + 1) * 2 ^ (b - L - 1) := by rw [← hb]; omega
  exact Nat.lt_of_mul_lt_mul_left h4

/-- **Ancestor valuation bound.** -/
theorem ancestor_bound {b k N Z S W Z' L : ℕ} (hcell : 2 ^ b = Z + 3 ^ k * N) (hN : 1 ≤ N)
    (hdec : Z = S + 3 ^ W * Z') (hSpos : 0 < S) (hS : 2 ^ (L + 1) ∣ S) (hLb : L + 1 ≤ b) (hW : W ≤ k) :
    3 ^ W < 2 ^ (b - L - 1) := by
  have hk : 3 ^ k = 3 ^ W * 3 ^ (k - W) := by rw [← pow_add]; congr 1; omega
  have hpk : 0 < 3 ^ k := Nat.pos_of_ne_zero (by positivity)
  have hNpos : 3 ^ k ≤ 3 ^ k * N := Nat.le_mul_of_pos_right _ (by omega)
  have hsum : 2 ^ b = S + (3 ^ W * Z' + 3 ^ k * N) := by rw [hcell, hdec, Nat.add_assoc]
  have hT : 2 ^ b - S = 3 ^ W * Z' + 3 ^ k * N := by rw [hsum, Nat.add_sub_cancel_left]
  have hTpos : 0 < 2 ^ b - S := by rw [hT]; exact Nat.lt_of_lt_of_le hpk (Nat.le_trans hNpos (Nat.le_add_left _ _))
  have hTlt : 2 ^ b - S < 2 ^ b := Nat.sub_lt (Nat.pos_of_ne_zero (by positivity)) hSpos
  refine anc_core (T := 2 ^ b - S) hTpos hTlt ?_ ?_ hLb
  · exact Nat.dvd_sub (pow_dvd_pow 2 hLb) hS
  · rw [hT, hk, Nat.mul_assoc, ← Nat.mul_add]
    exact Nat.dvd_mul_right _ _

/-- `Peel Z S W L Z'`: ANY chain `Z^(i-1) = 2^(L_i+1) + 3^(V_i) Z^(i)` with non-increasing `L_i` and arbitrary `V_i ≥ 0`; the peeled
part is `S`, the total exponent `W`, the last exponent `L`, the current tail `Z'`.  The valuation chain (`L_i` the top admissible
exponent, `V_i` the full 3-adic valuation) is one instance; nothing here forces that choice, which only makes the theorems stronger. -/
inductive Peel : ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | one (L V Z' : ℕ) : Peel (2 ^ (L + 1) + 3 ^ V * Z') (2 ^ (L + 1)) V L Z'
  | step {Z S W L Z₁ : ℕ} (L' V Z' : ℕ) : Peel Z S W L Z₁ → L' ≤ L → Z₁ = 2 ^ (L' + 1) + 3 ^ V * Z' →
      Peel Z (S + 2 ^ (L' + 1) * 3 ^ W) (W + V) L' Z'

theorem Peel.spec {Z S W L Z' : ℕ} (h : Peel Z S W L Z') : Z = S + 3 ^ W * Z' ∧ 2 ^ (L + 1) ∣ S ∧ 0 < S := by
  induction h with
  | one L V Z' => exact ⟨rfl, dvd_rfl, Nat.pos_of_ne_zero (by positivity)⟩
  | step L' V Z' _ hL hZ ih =>
    obtain ⟨e, d, hp⟩ := ih
    refine ⟨?_, ?_, Nat.add_pos_left hp _⟩
    · rw [e, hZ, pow_add]; ring
    · exact Nat.dvd_add (Nat.dvd_trans (pow_dvd_pow 2 (by omega)) d) (Dvd.intro _ rfl)

theorem ancestor_bound_peel {b k N Z S W Z' L : ℕ} (hcell : 2 ^ b = Z + 3 ^ k * N) (hN : 1 ≤ N)
    (h : Peel Z S W L Z') (hLb : L + 1 ≤ b) (hW : W ≤ k) : 3 ^ W < 2 ^ (b - L - 1) :=
  ancestor_bound hcell hN h.spec.1 h.spec.2.2 h.spec.2.1 hLb hW

/-- **Centre ancestors are low.**  `V` is a free parameter with `V ≤ W`, not tied to the last step of the `Peel`: what is proved is
that a chain reaching depth `W ≤ k` with `2^L + 2 ≤ 3^W` has `2L + 1 < b`.  A centre step (`2^L + 2 ≤ 3^(V_j)`, `V_j ≤ W_j`) is a special
case.  The sharper paper corollary `3^(W_(j-1)) (2^L + 2) < 2^(b-L-1)` is not formalised. -/
theorem centre_ancestor {b k N Z S W Z' L V : ℕ} (hcell : 2 ^ b = Z + 3 ^ k * N) (hN : 1 ≤ N)
    (h : Peel Z S W L Z') (hLb : L + 1 ≤ b) (hW : W ≤ k) (hVW : V ≤ W) (hc : 2 ^ L + 2 ≤ 3 ^ V) :
    2 * L + 1 < b := by
  have h1 := ancestor_bound_peel hcell hN h hLb hW
  have h2 : 3 ^ V ≤ 3 ^ W := Nat.pow_le_pow_right (by norm_num) hVW
  have h3 : 2 ^ L < 2 ^ (b - L - 1) := by omega
  have h4 : L < b - L - 1 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h3
  omega

/-- Control: the W₂ cell `(b, k) = (15, 9)`: `2^15 = 13085 + 3^9`, `13085 = 2^13 + 3 * 1631`; bound `3^1 < 2^(15-12-1)`. -/
example : (3 : ℕ) ^ 1 < 2 ^ (15 - 12 - 1) :=
  ancestor_bound_peel (b := 15) (k := 9) (N := 1) (Z := 13085) (by norm_num) (by norm_num)
    (Peel.one 12 1 1631) (by norm_num) (by norm_num)

/-- **Root tail.**  A centre step `Z = 2^(L+1) + 3^V * t` (`2^L + 2 ≤ 3^V`) of a number in the block of `L` (`Z < 2^(L+3)`), with `t` odd and
prime to 3, has `t = 1` or `t = 5`. -/
theorem root_tail {L V t Z : ℕ} (hZ : Z = 2 ^ (L + 1) + 3 ^ V * t) (hblock : Z < 2 ^ (L + 3))
    (hc : 2 ^ L + 2 ≤ 3 ^ V) (hodd : t % 2 = 1) (h3 : t % 3 ≠ 0) : t = 1 ∨ t = 5 := by
  have e1 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
  have e3 : 2 ^ (L + 3) = 8 * 2 ^ L := by rw [pow_add]; ring
  have h1 : 3 ^ V * t < 3 ^ V * 6 := by omega
  have h2 : t < 6 := Nat.lt_of_mul_lt_mul_left h1
  omega

/-- Both tails occur: `17 = 2^3 + 3^2 * 1` (`L = 2`) and `15031 = 2^12 + 3^7 * 5` (`L = 11`) satisfy every hypothesis. -/
example : (17 : ℕ) = 2 ^ (2 + 1) + 3 ^ 2 * 1 ∧ 17 < 2 ^ (2 + 3) ∧ 2 ^ 2 + 2 ≤ 3 ^ 2 := by decide
example : (15031 : ℕ) = 2 ^ (11 + 1) + 3 ^ 7 * 5 ∧ 15031 < 2 ^ (11 + 3) ∧ 2 ^ 11 + 2 ≤ 3 ^ 7 := by decide
/-- The hypothesis `Z < 2^(L+3)` is needed: `2^3 + 3^2 * 7 = 71` has `2^2 + 2 ≤ 3^2` and tail `7`. -/
example : (71 : ℕ) = 2 ^ (2 + 1) + 3 ^ 2 * 7 ∧ ¬ (71 < 2 ^ (2 + 3)) := by decide

#print axioms root_tail
#print axioms anc_core
#print axioms ancestor_bound
#print axioms ancestor_bound_peel
#print axioms centre_ancestor

end RelaxedCollatz.Hole35Light
