import RelaxedCollatz
import Attempts.pow3inf.Pow3Inf

/-!
# Track `dbns` (2026-12-02): full staircase chains `F_a`

Conventions (those of `RelaxedCollatz/ClosedForm.lean`): `cOf [g_0, g_1, …, g_{a-1}] =
∑_{j<a} 2^(g_j) 3^j`, and a *staircase* is a non-increasing list `g_0 ≥ g_1 ≥ … ≥ g_{a-1} ≥ 0`.
So the largest power of two sits on `3^0` and the 2-exponents fall as the 3-exponents rise:
the terms `2^(g_j) 3^j` form an *antichain-like* staircase in the `(2,3)`-exponent grid
(strictly decreasing `g` = no term divides another, the Erdős–Lewin condition).  This is the
OPPOSITE orientation of a double-base chain in the DBNS literature (there both exponents fall).

`InF a D` : `D` is a full chain of length `a` (every 3-exponent `0..a-1` used exactly once).

Main results:
* `reach_iff_inF` : `Reach n ↔ ∃ a h, 3^a n ≤ 2^h ∧ InF a (2^h - 3^a n)` (the cap `g_0 ≤ h` of the
  closed form is automatic).
* `inF_succ_iff` (Horner recursion from the top 3-exponent):
  `InF (a+1) D ↔ ∃ k z, InF a z ∧ D = 2^k (z + 3^a)`.
* `inF_extend` (the merging identity, read as padding at the top):
  `InF a z → InF (a+2) (2^(k+2) (z + 3^a))`, i.e. a chain of length `a+1` whose top exponent is
  `≥ 2` is also a chain of length `a+2`.
* `exists_window` : for every `c ≥ 1`, `M` there are `a ≥ 2`, `h` with
  `c 3^a < 2^h` and `M 2^h < (M+1) c 3^a` (Dirichlet, via `Pow3Inf.exists_good_pair`).
-/

namespace RelaxedCollatz.Dbns

open RelaxedCollatz

/-- `D` is a full staircase chain of length `a`. -/
def InF (a D : ℕ) : Prop := ∃ l : List ℕ, l.length = a ∧ l.Pairwise (· ≥ ·) ∧ cOf l = D

theorem cOf_append' (l m : List ℕ) : cOf (l ++ m) = cOf l + 3 ^ l.length * cOf m := by
  induction l with
  | nil => simp [cOf]
  | cons h t ih => simp only [List.cons_append, cOf, ih, List.length_cons, pow_succ]; ring

theorem cOf_map_add (k : ℕ) (l : List ℕ) : cOf (l.map (· + k)) = 2 ^ k * cOf l := by
  induction l with
  | nil => simp [cOf]
  | cons h t ih => simp only [List.map_cons, cOf, ih, pow_add]; ring

theorem inF_zero_iff (D : ℕ) : InF 0 D ↔ D = 0 := by
  constructor
  · rintro ⟨l, hl, -, rfl⟩
    rw [List.length_eq_zero_iff] at hl; subst hl; rfl
  · rintro rfl; exact ⟨[], rfl, List.Pairwise.nil, rfl⟩

/-- Doubling a chain keeps its length. -/
theorem InF.shift {a z : ℕ} (H : InF a z) (k : ℕ) : InF a (2 ^ k * z) := by
  obtain ⟨l, hl, hp, rfl⟩ := H
  refine ⟨l.map (· + k), by simp [hl], ?_, cOf_map_add k l⟩
  rw [List.pairwise_map]; exact hp.imp (fun h => by omega)

/-- Horner step, backwards direction. -/
theorem inF_horner {a z : ℕ} (H : InF a z) (k : ℕ) : InF (a + 1) (2 ^ k * (z + 3 ^ a)) := by
  obtain ⟨l, hl, hp, rfl⟩ := H
  refine ⟨(l ++ [0]).map (· + k), by simp [hl], ?_, ?_⟩
  · rw [List.pairwise_map, List.pairwise_append]
    refine ⟨hp.imp (fun h => by omega), List.pairwise_singleton _ _, ?_⟩
    intro u _ v hv; simp only [List.mem_singleton] at hv; omega
  · rw [cOf_map_add, cOf_append_zero, hl]

/-- **Horner recursion.** `F_{a+1} = { 2^k (z + 3^a) : z ∈ F_a, k ≥ 0 }`. -/
theorem inF_succ_iff (a D : ℕ) : InF (a + 1) D ↔ ∃ k z, InF a z ∧ D = 2 ^ k * (z + 3 ^ a) := by
  constructor
  · rintro ⟨l, hl, hp, rfl⟩
    have hne : l ≠ [] := by intro h; rw [h] at hl; simp at hl
    set g := l.getLast hne with hg
    have hsplit := (List.dropLast_append_getLast hne).symm
    set l0 := l.dropLast with hl0
    have hlen0 : l0.length = a := by rw [hl0, List.length_dropLast, hl]; rfl
    have hp' : (l0 ++ [g]).Pairwise (· ≥ ·) := by rw [← hsplit]; exact hp
    rw [List.pairwise_append] at hp'
    obtain ⟨hp0, -, hge⟩ := hp'
    have hge' : ∀ x ∈ l0, g ≤ x := fun x hx => hge x hx g (List.mem_singleton_self _)
    refine ⟨g, cOf (l0.map (· - g)), ⟨l0.map (· - g), by simp [hlen0], ?_, rfl⟩, ?_⟩
    · rw [List.pairwise_map]
      exact List.Pairwise.imp_of_mem (fun {x y} hx hy hxy => by
        have := hge' x hx; have := hge' y hy; omega) hp0
    · have e1 : l0 = (l0.map (· - g)).map (· + g) := by
        rw [List.map_map]
        conv_lhs => rw [← List.map_id l0]
        apply List.map_congr_left
        intro x hx; simp only [Function.comp, id]; have := hge' x hx; omega
      have e2 : cOf l = cOf l0 + 3 ^ a * 2 ^ g := by
        conv_lhs => rw [hsplit]
        rw [cOf_append', hlen0, ← hg]; simp [cOf]
      rw [e2]
      conv_lhs => rw [e1]
      rw [cOf_map_add]; ring
  · rintro ⟨k, z, hz, rfl⟩; exact inF_horner hz k

/-- **Top padding (merging identity).** `2^(k+2) (z + 3^a) = 2^k ((4z + 3^a) + 3^(a+1))`. -/
theorem inF_extend {a z : ℕ} (H : InF a z) (k : ℕ) : InF (a + 2) (2 ^ (k + 2) * (z + 3 ^ a)) := by
  have h1 : InF (a + 1) (2 ^ 0 * (2 ^ 2 * z + 3 ^ a)) := inF_horner (H.shift 2) 0
  have h2 := inF_horner h1 k
  convert h2 using 1
  rw [pow_add, pow_succ]; ring

/-- **Closed form in chain language.** -/
theorem reach_iff_inF {n : ℕ} (hn : 0 < n) :
    Reach n ↔ ∃ a h, 3 ^ a * n ≤ 2 ^ h ∧ InF a (2 ^ h - 3 ^ a * n) := by
  rw [reach_iff_hasFormula hn]
  constructor
  · rintro ⟨h, l, hp, -, he⟩
    exact ⟨l.length, h, by omega, l, rfl, hp, by omega⟩
  · rintro ⟨a, h, hle, l, hl, hp, he⟩
    refine ⟨h, l, hp, ?_, ?_⟩
    · intro g hg
      have h1 := two_pow_le_cOf l hg
      have h2 : 0 < 3 ^ a * n := by positivity
      have : 2 ^ g < 2 ^ h := by omega
      exact le_of_lt ((Nat.pow_lt_pow_iff_right (by norm_num)).mp this)
    · rw [hl]; omega

/-! ## Windows for `2^h / 3^a` -/

/-- Bernoulli-type growth: `s^m (s + m) ≤ s t^m` when `s + 1 ≤ t`. -/
theorem pow_growth (s t : ℕ) (hst : s + 1 ≤ t) : ∀ m : ℕ, s ^ m * (s + m) ≤ s * t ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := pow_growth s t hst m
    have hsm : s ^ m ≤ t ^ m := Nat.pow_le_pow_left (by omega) m
    have e1 : s ^ (m + 1) * (s + (m + 1)) = s * (s ^ m * (s + m)) + s * s ^ m := by ring
    have e2 : s * t ^ (m + 1) = s * (t ^ m * t) := by ring
    rw [e1, e2]
    have : s * (s ^ m * (s + m)) ≤ s * (s * t ^ m) := Nat.mul_le_mul_left _ ih
    have h3 : s * s ^ m ≤ s * t ^ m := Nat.mul_le_mul_left _ hsm
    have h4 : s * (s * t ^ m) + s * t ^ m ≤ s * (t ^ m * t) := by
      have : s * (t ^ m * t) = s * t ^ m * t := by ring
      rw [this]
      have := Nat.mul_le_mul_left (s * t ^ m) hst
      nlinarith
    omega

/-- A ratio `t/s > 1` of naturals has unbounded powers. -/
theorem exists_pow_gt (c s t : ℕ) (hs : 0 < s) (hst : s + 1 ≤ t) : ∃ m, c * s ^ m < t ^ m := by
  refine ⟨c * s + s, ?_⟩
  have h := pow_growth s t hst (c * s + s)
  have e : s ^ (c * s + s) * (s + (c * s + s)) = s * (s ^ (c * s + s) * (c + 2)) := by ring
  rw [e] at h
  have h' := Nat.le_of_mul_le_mul_left h hs
  nlinarith [pow_pos hs (c * s + s)]

/-- **Window lemma.** If `s < t` and `M t < (M+1) s` then for every `c ≥ 1` some power `m ≥ 1`
has `c s^m < t^m` and `M t^m < (M+1) c s^m`. -/
theorem window_pow (c s t M : ℕ) (hc : 1 ≤ c) (hst : s < t) (hM : M * t < (M + 1) * s) :
    ∃ m, 1 ≤ m ∧ c * s ^ m < t ^ m ∧ M * t ^ m < (M + 1) * (c * s ^ m) := by
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; simp at hM
    · exact h
  have hex := exists_pow_gt c s t hs hst
  classical
  set m := Nat.find hex with hm
  have hspec : c * s ^ m < t ^ m := Nat.find_spec hex
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0] at hspec; simp at hspec; omega
    · exact h0
  have hmin : ¬ (c * s ^ (m - 1) < t ^ (m - 1)) := Nat.find_min hex (by omega)
  push Not at hmin
  refine ⟨m, hm1, hspec, ?_⟩
  obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [hm'] at hspec hmin ⊢
  simp only [Nat.add_sub_cancel] at hmin
  have hpos : 0 < c * s ^ m' := by positivity
  calc M * t ^ (m' + 1) = (M * t) * t ^ m' := by ring
    _ ≤ (M * t) * (c * s ^ m') := Nat.mul_le_mul_left _ hmin
    _ < ((M + 1) * s) * (c * s ^ m') := Nat.mul_lt_mul_of_pos_right hM hpos
    _ = (M + 1) * (c * s ^ (m' + 1)) := by ring

/-- **Windows for `2^h/3^a`.** For `c ≥ 1` and any `M` there are `a ≥ 2` and `h` with
`c 3^a < 2^h` and `M 2^h < (M+1) c 3^a`, i.e. `2^h/3^a ∈ (c, c (1 + 1/M))`. -/
theorem exists_window (c M : ℕ) (hc : 1 ≤ c) :
    ∃ a h, 2 ≤ a ∧ c * 3 ^ a < 2 ^ h ∧ M * 2 ^ h < (M + 1) * (c * 3 ^ a) := by
  obtain ⟨A, K, h1, h2⟩ := Pow3Inf.exists_good_pair (M + 1)
  set N := 2 * 3 ^ (M + 1) with hN
  have hNM : M + 2 ≤ N := by
    have : M + 1 < 3 ^ (M + 1) := Nat.lt_pow_self (by norm_num)
    omega
  have h2' : N * 2 ^ A < N * 3 ^ K + 3 ^ K := by
    rw [Nat.mul_sub] at h2; omega
  have hK : 2 ≤ K := by
    by_contra hK
    push Not at hK
    have hN6 : 6 ≤ N := by
      have : 3 ≤ 3 ^ (M + 1) := Nat.le_self_pow (by omega) 3
      omega
    interval_cases K
    · simp only [pow_zero] at h1 h2'
      have h1' : 2 ≤ 2 ^ A := h1
      have : N * 2 ^ A ≥ N * 2 := Nat.mul_le_mul_left _ h1'
      omega
    · simp only [pow_one] at h1 h2'
      have h4 : 4 ≤ 2 ^ A := by omega
      have : N * 2 ^ A ≥ N * 4 := Nat.mul_le_mul_left _ h4
      omega
  -- `M 2^A < (M+1) 3^K`
  have hM' : M * 2 ^ A < (M + 1) * 3 ^ K := by
    have e1 : (N - M) * 2 ^ A ≥ (N - M) * (3 ^ K + 1) := Nat.mul_le_mul_left _ (by omega)
    have e2 : N * 2 ^ A = M * 2 ^ A + (N - M) * 2 ^ A := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
    have e3 : (N - M) * (3 ^ K + 1) = (N - M) * 3 ^ K + (N - M) := by ring
    have e4 : N * 3 ^ K = M * 3 ^ K + (N - M) * 3 ^ K := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
    have e5 : (M + 1) * 3 ^ K = M * 3 ^ K + 3 ^ K := by ring
    have : (N - M) ≥ 2 := by omega
    nlinarith
  obtain ⟨m, hm1, hA, hB⟩ := window_pow c (3 ^ K) (2 ^ A) M hc h1 hM'
  refine ⟨K * m, A * m, ?_, ?_, ?_⟩
  · nlinarith
  · rw [pow_mul, pow_mul]; exact hA
  · rw [pow_mul, pow_mul]; exact hB


/-!
# Track `dbns`: relaxation (R2) — drop monotonicity, keep contiguity and unsigned digits

`U a D` : `D = ∑_{j<a} 2^(g_j) 3^j` for SOME list `g` of length `a` (no order condition).

* `u_interval` : for every `j`, `U (j+2)` contains every `x` prime to `3` with
  `8·3^j - 4 ≤ x` and `2x ≤ 33·3^j - 1`; moreover all exponents can be taken `≤ 4`.
  (Bottom-up induction: peel `2^g` with `g ≤ 3` off the `3^0` slot, choosing between two
  digits so that the quotient stays prime to `3`.)
* `nonmono_all` : for EVERY `n ≥ 1` there are `a, h` and a list `l` of length `a`, all entries
  `≤ 4`, with `2^h = 3^a n + cOf l`.

Coverage is the same statement with `l` non-increasing.  So monotonicity of the 2-exponents is
the whole difficulty once contiguity is kept.
-/



/-- Full chain of length `a` with no order condition and exponents `≤ 4`. -/
def U (a D : ℕ) : Prop := ∃ l : List ℕ, l.length = a ∧ (∀ g ∈ l, g ≤ 4) ∧ cOf l = D

theorem U.cons {a q : ℕ} (H : U a q) {g : ℕ} (hg : g ≤ 4) : U (a + 1) (3 * q + 2 ^ g) := by
  obtain ⟨l, hl, hb, rfl⟩ := H
  refine ⟨g :: l, by simp [hl], ?_, rfl⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hg
  · exact hb x hx

theorem u_two (g0 g1 : ℕ) (h0 : g0 ≤ 4) (h1 : g1 ≤ 4) : U 2 (3 * 2 ^ g1 + 2 ^ g0) := by
  refine ⟨[g0, g1], rfl, ?_, by simp [cOf]⟩
  intro x hx; simp at hx; omega

/-- **Interval covering for non-monotone chains.** -/
theorem u_interval : ∀ j x : ℕ, x % 3 ≠ 0 → 8 * 3 ^ j ≤ x + 4 → 2 * x + 1 ≤ 33 * 3 ^ j →
    U (j + 2) x := by
  intro j
  induction j with
  | zero =>
    intro x h3 hlo hhi
    simp only [pow_zero, mul_one] at hlo hhi
    have hx : x = 4 ∨ x = 5 ∨ x = 7 ∨ x = 8 ∨ x = 10 ∨ x = 11 ∨ x = 13 ∨ x = 14 ∨ x = 16 := by
      omega
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact u_two 0 0 (by norm_num) (by norm_num)
    · exact u_two 1 0 (by norm_num) (by norm_num)
    · exact u_two 2 0 (by norm_num) (by norm_num)
    · exact u_two 1 1 (by norm_num) (by norm_num)
    · exact u_two 2 1 (by norm_num) (by norm_num)
    · exact u_two 3 0 (by norm_num) (by norm_num)
    · exact u_two 0 2 (by norm_num) (by norm_num)
    · exact u_two 3 1 (by norm_num) (by norm_num)
    · exact u_two 2 2 (by norm_num) (by norm_num)
  | succ j ih =>
    intro x h3 hlo hhi
    set P := 3 ^ j with hP
    have hP' : 3 ^ (j + 1) = 3 * P := by rw [pow_succ]; ring
    rw [hP'] at hlo hhi
    -- choose the digit `2^g`, `g ≤ 3`, with quotient prime to 3
    have key : ∃ g q, g ≤ 3 ∧ x = 3 * q + 2 ^ g ∧ q % 3 ≠ 0 ∧ 8 * P ≤ q + 4 ∧ 2 * q + 1 ≤ 33 * P := by
      have hP1 : 1 ≤ P := Nat.one_le_pow _ _ (by norm_num)
      by_cases h1 : x % 3 = 1
      · by_cases h9 : (x - 1) / 3 % 3 = 0
        · exact ⟨2, (x - 4) / 3, by norm_num, by norm_num; omega, by omega, by omega, by omega⟩
        · exact ⟨0, (x - 1) / 3, by norm_num, by norm_num; omega, h9, by omega, by omega⟩
      · have h2 : x % 3 = 2 := by omega
        by_cases h9 : (x - 2) / 3 % 3 = 0
        · exact ⟨3, (x - 8) / 3, by norm_num, by norm_num; omega, by omega, by omega, by omega⟩
        · exact ⟨1, (x - 2) / 3, by norm_num, by norm_num; omega, h9, by omega, by omega⟩
    obtain ⟨g, q, hg, rfl, hq3, hqlo, hqhi⟩ := key
    exact (ih q hq3 hqlo hqhi).cons (by omega)

/-- **(R2) Non-monotone full chains reach every `n`.** -/
theorem nonmono_all (n : ℕ) (hn : 0 < n) :
    ∃ a h : ℕ, ∃ l : List ℕ, l.length = a ∧ (∀ g ∈ l, g ≤ 4) ∧ 2 ^ h = 3 ^ a * n + cOf l := by
  obtain ⟨a, h, ha, hlo, hhi⟩ := exists_window (n + 1) (2 * (n + 1)) (by omega)
  obtain ⟨j, rfl⟩ : ∃ j, a = j + 2 := ⟨a - 2, by omega⟩
  set P := 3 ^ j with hP
  have e : 3 ^ (j + 2) = 9 * P := by rw [pow_add]; ring
  rw [e] at hlo hhi
  set H := 2 ^ h with hH
  set x := H - 9 * P * n with hx
  have hP1 : 1 ≤ P := Nat.one_le_pow _ _ (by norm_num)
  -- size: 9P(n+1) < H and 2(n+1) H < (2(n+1)+1)(n+1) 9P
  have hxlo : 9 * P < x := by
    have : (n + 1) * (9 * P) = 9 * P * n + 9 * P := by ring
    omega
  have hxhi : 2 * x + 1 ≤ 33 * P := by
    -- from hhi: 2(n+1) H < (2n+3)(n+1)·9P  ⇒  2H < (2n+3)·9P
    have h1 : 2 * H < (2 * n + 3) * (9 * P) := by
      have hn1 : 0 < n + 1 := by omega
      have : (n + 1) * (2 * H) < (n + 1) * ((2 * n + 3) * (9 * P)) := by
        calc (n + 1) * (2 * H) = 2 * (n + 1) * H := by ring
          _ < (2 * (n + 1) + 1) * ((n + 1) * (9 * P)) := hhi
          _ = (n + 1) * ((2 * n + 3) * (9 * P)) := by ring
      exact Nat.lt_of_mul_lt_mul_left this
    have : (2 * n + 3) * (9 * P) = 2 * (9 * P * n) + 27 * P := by ring
    omega
  have hx3 : x % 3 ≠ 0 := by
    have h2 : H % 3 ≠ 0 := two_pow_mod_three_ne_zero h
    have : (9 * P * n) % 3 = 0 := by
      rw [Nat.mul_assoc, Nat.mul_mod]; simp
    omega
  obtain ⟨l, hl, hb, hc⟩ := u_interval j x hx3 (by omega) hxhi
  refine ⟨j + 2, h, l, hl, hb, ?_⟩
  rw [e, hc]; omega


/-! ## Relaxation (R1) — allow gaps in the 3-exponents (keep monotone, unsigned)

Gap chains: a list of `Option ℕ`; `none` at position `j` means the slot `3^j` is empty.
`cG [e_0, …, e_{a-1}] = ∑_{j : e_j = some g} 2^g 3^j`, monotone = the present exponents are
non-increasing.  Dynamically an empty slot is the extra forward move `x ↦ 3x`, i.e. the extra
backward move `x ↦ x/3`: `Reach3` is the closure of `{1}` under `2x`, `(x-1)/3`, `x/3`.

* `erdos_lewin` : every `m < 3^a` is a gap chain of length `a` (strictly decreasing exponents
  even).  This is the Erdős–Lewin (1996) proof that `{2^i 3^j}` is "d-complete", written so
  that the orientation (largest 2-power on the smallest 3-power) is visible.
* `reach3_of_gstair` : closed form ⇒ `Reach3`.
* `reach3_all` : every `n ≥ 1` is in `Reach3`.
-/

/-- Value of a gap chain. -/
def cG : List (Option ℕ) → ℕ
  | [] => 0
  | none :: t => 3 * cG t
  | some g :: t => 3 * cG t + 2 ^ g

/-- Closure of `{1}` under `2x`, `(x-1)/3` and `x/3`. -/
inductive Reach3 : ℕ → Prop
  | one : Reach3 1
  | double {x : ℕ} : Reach3 x → Reach3 (2 * x)
  | third {x : ℕ} : 0 < x → Reach3 (3 * x + 1) → Reach3 x
  | div3 {x : ℕ} : 0 < x → Reach3 (3 * x) → Reach3 x

theorem Reach.reach3 {n : ℕ} (h : Reach n) : Reach3 n := by
  induction h with
  | one => exact Reach3.one
  | double _ ih => exact Reach3.double ih
  | third hx _ ih => exact Reach3.third hx ih

theorem Reach3.two_pow_mul {y : ℕ} (hy : Reach3 y) (a : ℕ) : Reach3 (2 ^ a * y) := by
  induction a with
  | zero => simpa using hy
  | succ a ih => rw [pow_succ, mul_comm (2 ^ a) 2, mul_assoc]; exact Reach3.double ih

theorem cG_append (l m : List (Option ℕ)) : cG (l ++ m) = cG l + 3 ^ l.length * cG m := by
  induction l with
  | nil => simp [cG]
  | cons e t ih =>
    cases e <;> simp only [List.cons_append, cG, ih, List.length_cons, pow_succ] <;> ring

theorem cG_replicate_none (k : ℕ) : cG (List.replicate k none) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, cG, ih]

/-- The present exponents of a gap chain. -/
def pres : List (Option ℕ) → List ℕ
  | [] => []
  | none :: t => pres t
  | some g :: t => g :: pres t

theorem pres_replicate_none (k : ℕ) : pres (List.replicate k none) = [] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, pres, ih]

theorem pres_append (l m : List (Option ℕ)) : pres (l ++ m) = pres l ++ pres m := by
  induction l with
  | nil => rfl
  | cons e t ih => cases e <;> simp [pres, ih]

def shiftG (l : List (Option ℕ)) : List (Option ℕ) := l.map (Option.map (· + 1))

theorem cG_shiftG (l : List (Option ℕ)) : cG (shiftG l) = 2 * cG l := by
  induction l with
  | nil => rfl
  | cons e t ih =>
    cases e <;> simp only [shiftG, List.map_cons, Option.map, cG] at ih ⊢ <;> rw [ih] <;> ring

theorem pres_shiftG (l : List (Option ℕ)) :
    pres (shiftG l) = (pres l).map (· + 1) := by
  induction l with
  | nil => rfl
  | cons e t ih =>
    cases e <;> simp only [shiftG, List.map_cons, Option.map, pres] at ih ⊢ <;> simp [ih]

theorem two_pow_le_cG : ∀ (l : List (Option ℕ)) {g : ℕ}, g ∈ pres l → 2 ^ g ≤ cG l
  | [], _, hg => by simp [pres] at hg
  | none :: t, g, hg => by
    simp only [pres] at hg
    have := two_pow_le_cG t hg; simp only [cG]; omega
  | some h :: t, g, hg => by
    simp only [pres, List.mem_cons] at hg
    simp only [cG]
    rcases hg with hgh | hg
    · subst hgh; omega
    · have := two_pow_le_cG t hg
      exact le_add_right (le_trans this (Nat.le_mul_of_pos_left _ (by norm_num)))

/-- **Erdős–Lewin, staircase form.** Every `m < 3^a` is `∑_{j ∈ S} 2^(g_j) 3^j` with `S ⊆ [0,a)`
and `g` strictly decreasing along `S`. -/
theorem erdos_lewin : ∀ m a : ℕ, m < 3 ^ a → ∃ l : List (Option ℕ), l.length = a ∧
    (pres l).Pairwise (· > ·) ∧ cG l = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro a hma
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · refine ⟨List.replicate a none, by simp, ?_, cG_replicate_none a⟩
      rw [pres_replicate_none]; exact List.Pairwise.nil
    by_cases hev : m % 2 = 0
    · obtain ⟨l, hl, hp, hc⟩ := ih (m / 2) (by omega) a (by omega)
      refine ⟨shiftG l, by simp [shiftG, hl], ?_, ?_⟩
      · rw [pres_shiftG, List.pairwise_map]; exact hp.imp (fun h => by omega)
      · rw [cG_shiftG, hc]; omega
    · -- odd: peel the largest power of three
      set b := Nat.log 3 m with hb
      have hb1 : 3 ^ b ≤ m := Nat.pow_log_le_self 3 (by omega)
      have hb2 : m < 3 ^ (b + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
      have hba : b < a := by
        by_contra h; push Not at h
        have : 3 ^ a ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) h
        omega
      have h3odd : 3 ^ b % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
      have hb2' : m < 3 * 3 ^ b := by rw [pow_succ] at hb2; omega
      set m' := (m - 3 ^ b) / 2 with hm'
      have hm'lt : m' < 3 ^ b := by omega
      obtain ⟨l, hl, hp, hc⟩ := ih m' (by omega) b hm'lt
      refine ⟨shiftG l ++ (some 0 :: List.replicate (a - b - 1) none), ?_, ?_, ?_⟩
      · simp [shiftG, hl]; omega
      · rw [pres_append, pres_shiftG, List.pairwise_append]
        simp only [pres, pres_replicate_none]
        refine ⟨by rw [List.pairwise_map]; exact hp.imp (fun h => by omega),
          List.pairwise_singleton _ _, ?_⟩
        intro u hu v hv
        simp only [List.mem_singleton] at hv
        obtain ⟨w, -, rfl⟩ := List.mem_map.mp hu
        omega
      · rw [cG_append, cG_shiftG, hc]
        simp only [shiftG, List.length_map, hl, cG, cG_replicate_none]
        omega

/-- Closed form with gaps ⇒ `Reach3`. -/
theorem reach3_of_gstair (n : ℕ) (hn : 0 < n) : ∀ (l : List (Option ℕ)) (a y : ℕ), Reach3 y →
    (pres l).Pairwise (· ≥ ·) → (∀ g ∈ pres l, g ≤ a) →
    2 ^ a * y = 3 ^ l.length * n + cG l → Reach3 n := by
  intro l
  induction l with
  | nil =>
    intro a y hy _ _ he
    simp only [List.length_nil, pow_zero, one_mul, cG, add_zero] at he
    rw [← he]; exact hy.two_pow_mul a
  | cons e t ih =>
    cases e with
    | none =>
      intro a y hy hp hb he
      simp only [pres] at hp hb
      simp only [List.length_cons, cG] at he
      have h3 : 3 ∣ 2 ^ a * y := ⟨3 ^ t.length * n + cG t, by rw [he, pow_succ]; ring⟩
      have hcop : Nat.Coprime 3 (2 ^ a) := Nat.Coprime.pow_right a (by norm_num)
      obtain ⟨y', rfl⟩ := hcop.dvd_of_dvd_mul_left h3
      have hy'pos : 0 < y' := by
        rcases Nat.eq_zero_or_pos y' with h0 | h0
        · subst h0; simp at he; have : 0 < 3 ^ (t.length + 1) * n := by positivity
          omega
        · exact h0
      refine ih a y' (Reach3.div3 hy'pos hy) hp hb ?_
      have : 3 * (2 ^ a * y') = 3 * (3 ^ t.length * n + cG t) := by rw [pow_succ] at he; linarith
      omega
    | some h =>
      intro a y hy hp hb he
      simp only [pres] at hp hb
      have hha : h ≤ a := hb h (List.mem_cons_self)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hha
      simp only [List.length_cons, cG] at he
      have hdvd3 : 2 ^ h ∣ 3 * (3 ^ t.length * n + cG t) := by
        have h1 : 2 ^ h ∣ 2 ^ (h + d) * y := Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) y
        have h2 : 2 ^ (h + d) * y = 3 * (3 ^ t.length * n + cG t) + 2 ^ h := by
          rw [he, pow_succ]; ring
        rw [h2] at h1
        exact (Nat.dvd_add_left (dvd_refl _)).mp h1
      have hcop : Nat.Coprime (2 ^ h) 3 := Nat.Coprime.pow_left h (by norm_num)
      obtain ⟨x, hx⟩ := hcop.dvd_of_dvd_mul_left hdvd3
      have hxpos : 0 < x := by
        rcases Nat.eq_zero_or_pos x with h0 | h0
        · subst h0
          have : 0 < 3 ^ t.length * n := by positivity
          omega
        · exact h0
      have h3 : 2 ^ d * y = 3 * x + 1 := by
        have h2 : 2 ^ (h + d) * y = 3 * (2 ^ h * x) + 2 ^ h := by
          rw [he, pow_succ, ← hx]; ring
        have h4 : 2 ^ h * (2 ^ d * y) = 2 ^ h * (3 * x + 1) := by
          rw [← mul_assoc, ← pow_add, h2]; ring
        exact Nat.eq_of_mul_eq_mul_left (by positivity) h4
      have hr : Reach3 (3 * x + 1) := by rw [← h3]; exact hy.two_pow_mul d
      refine ih h x (Reach3.third hxpos hr) (List.Pairwise.of_cons hp) ?_ hx.symm
      intro u hu
      exact List.rel_of_pairwise_cons hp hu

/-- **(R1) With gaps allowed, every `n` is reachable**: the closure of `{1}` under
`x ↦ 2x`, `x ↦ (x-1)/3`, `x ↦ x/3` is all of `ℕ_{>0}`. -/
theorem reach3_all (n : ℕ) (hn : 0 < n) : Reach3 n := by
  obtain ⟨a, h, -, hlo, hhi⟩ := exists_window n n hn
  have hhi' : 2 ^ h < (n + 1) * 3 ^ a := by
    have : n * 2 ^ h < n * ((n + 1) * 3 ^ a) := by
      calc n * 2 ^ h < (n + 1) * (n * 3 ^ a) := hhi
        _ = n * ((n + 1) * 3 ^ a) := by ring
    exact Nat.lt_of_mul_lt_mul_left this
  have hlo' : 3 ^ a * n < 2 ^ h := by linarith
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ h = 3 ^ a * n + m := ⟨2 ^ h - 3 ^ a * n, by omega⟩
  have hm3 : m < 3 ^ a := by
    have : (n + 1) * 3 ^ a = 3 ^ a * n + 3 ^ a := by ring
    omega
  obtain ⟨l, hl, hp, hc⟩ := erdos_lewin m a hm3
  refine reach3_of_gstair n hn l h 1 Reach3.one (hp.imp (fun h => le_of_lt h)) ?_ ?_
  · intro g hg
    have h1 := two_pow_le_cG l hg
    have h2 : cG l < 2 ^ h := by
      rw [hc, hm]; have : 0 < 3 ^ a * n := by positivity
      omega
    have : 2 ^ g < 2 ^ h := lt_of_le_of_lt h1 h2
    exact le_of_lt ((Nat.pow_lt_pow_iff_right (by norm_num)).mp this)
  · rw [hl, hc, mul_one, hm]

/-! ## Relaxation (R3) — signed digits (keep monotone, contiguous)

Allowing the digit `-1` (backward move `(x+1)/3`, forward move `x ↦ 3x - 1`) trivialises the
problem: from odd `n ≥ 3`, one of `3n ± 1` is divisible by `4` and `(3n ± 1)/4 < n`. -/

/-- Closure of `{1}` under `2x`, `(x-1)/3`, `(x+1)/3`. -/
inductive ReachPM : ℕ → Prop
  | one : ReachPM 1
  | double {x : ℕ} : ReachPM x → ReachPM (2 * x)
  | third {x : ℕ} : 0 < x → ReachPM (3 * x + 1) → ReachPM x
  | thirdm {x : ℕ} : 0 < x → ReachPM (3 * x - 1) → ReachPM x

/-- **(R3) With signed digits, every `n` is reachable** (descent in one or two moves). -/
theorem reachPM_all : ∀ n : ℕ, 0 < n → ReachPM n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 2 with h1 | h2
    · have : n = 1 := by omega
      subst this; exact ReachPM.one
    by_cases hev : n % 2 = 0
    · have := ReachPM.double (ih (n / 2) (by omega) (by omega))
      rwa [show 2 * (n / 2) = n by omega] at this
    by_cases h4 : n % 4 = 1
    · have hq := ih ((3 * n + 1) / 4) (by omega) (by omega)
      have := ReachPM.double (ReachPM.double hq)
      rw [show 2 * (2 * ((3 * n + 1) / 4)) = 3 * n + 1 by omega] at this
      exact ReachPM.third hn this
    · have hq := ih ((3 * n - 1) / 4) (by omega) (by omega)
      have := ReachPM.double (ReachPM.double hq)
      rw [show 2 * (2 * ((3 * n - 1) / 4)) = 3 * n - 1 by omega] at this
      exact ReachPM.thirdm hn this

end RelaxedCollatz.Dbns

#print axioms RelaxedCollatz.Dbns.reach_iff_inF
#print axioms RelaxedCollatz.Dbns.inF_succ_iff
#print axioms RelaxedCollatz.Dbns.inF_extend
#print axioms RelaxedCollatz.Dbns.exists_window
#print axioms RelaxedCollatz.Dbns.u_interval
#print axioms RelaxedCollatz.Dbns.nonmono_all
#print axioms RelaxedCollatz.Dbns.erdos_lewin
#print axioms RelaxedCollatz.Dbns.reach3_all
#print axioms RelaxedCollatz.Dbns.reachPM_all
