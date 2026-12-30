import Attempts.hole35.TowerPF2Light

/-!
# Track `hole35`, round 389 (ledger A913): the `a = 2` band of the PF₂-uncovered set, certified at endpoint `(1, 1)`

Paper: notes §1813–§1816.  The `a = 2` part of `U` is `q = 3^j + 4t`, `t ∈ (3^(j−1), 3^j/2)` odd.  Put `j = d + 1`,
`t = 3^d + s` (`s` even, `2s < 3^d`).  At the endpoint `(i, b') = (1, 1)` the class is
`−(q + 3^d)/3^d = −4(2·3^d + s)/3^d`: two halvings reach `x = −2 − s/3^d ∈ (−5/2, −2)` with even numerator, and
Lemma F applies to `s = 2^a u` whenever `u < 3^(d−a+1)` — **automatically when `v₂(s) ≤ 4`** (`small_v2_bound`).
PF₂ missed these because it decomposes the same endpoint with the original odd part `t` instead of `s = t − 3^d`.

* `a2band_cert` : `s = 2^a u`, `1 ≤ a ≤ d`, `u` odd, `u < 3^(d−a+1)` ⟹ `Esc (3^(d+1) + 4(3^d + s) + 3^d) d`.
* `small_v2_bound` : `1 ≤ a ≤ 4`, `a ≤ d`, `2·2^a u < 3^d` ⟹ `u < 3^(d−a+1)`.
* `a2band_small_v2` : every band element with `v₂(t − 3^(j−1)) ≤ 4` is defused at `(1, 1)` (`≥ 15/16` of the band, all `j`).
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

theorem a2band_cert {d a u : Nat} (ha : 1 ≤ a) (had : a ≤ d) (hu : u % 2 = 1) (hlt : u < 3 ^ (d - a + 1)) :
    Esc (3 ^ (d + 1) + 4 * (3 ^ d + 2 ^ a * u) + 3 ^ d * 1) d := by
  have key : 3 ^ (d + 1) + 4 * (3 ^ d + 2 ^ a * u) + 3 ^ d * 1 = 2 ^ 2 * (2 * 3 ^ d + 2 ^ a * u) := by
    rw [Nat.pow_succ]; ring
  rw [key]
  exact esc_PF2 ha had hu hlt

theorem small_v2_bound {a d u : Nat} (ha1 : 1 ≤ a) (ha4 : a ≤ 4) (had : a ≤ d) (hs : 2 * (2 ^ a * u) < 3 ^ d) :
    u < 3 ^ (d - a + 1) := by
  have e : 3 ^ d = 3 ^ (a - 1) * 3 ^ (d - a + 1) := by rw [← Nat.pow_add]; congr 1; omega
  rw [e] at hs
  generalize 3 ^ (d - a + 1) = P at hs ⊢
  rcases (by omega : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4) with rfl | rfl | rfl | rfl <;> norm_num at hs ⊢ <;> omega

/-- **Small `v₂`**: band elements with `v₂(s) ≤ 4` are defused at `(1, 1)`. -/
theorem a2band_small_v2 {d a u : Nat} (ha1 : 1 ≤ a) (ha4 : a ≤ 4) (had : a ≤ d) (hu : u % 2 = 1)
    (hs : 2 * (2 ^ a * u) < 3 ^ d) : Esc (3 ^ (d + 1) + 4 * (3 ^ d + 2 ^ a * u) + 3 ^ d * 1) d :=
  a2band_cert ha1 had hu (small_v2_bound ha1 ha4 had hs)

/-- Control: `j = 4` (`d = 3`), `t = 29 = 27 + 2`, `q = 81 + 116 = 197` (in `U`): `s = 2 = 2^1·1`. -/
example : Esc (3 ^ (3 + 1) + 4 * (3 ^ 3 + 2 ^ 1 * 1) + 3 ^ 3 * 1) 3 :=
  a2band_small_v2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

#print axioms a2band_cert
#print axioms small_v2_bound
#print axioms a2band_small_v2

end RelaxedCollatz.Hole35Light
