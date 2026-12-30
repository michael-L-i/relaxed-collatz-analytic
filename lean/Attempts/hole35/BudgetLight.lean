import Attempts.hole35.DoubleLight

/-!
# Track `hole35`, round 313 (ledger A837): the row-budget certificate grammar `RB` — sound and complete

Paper: notes §1544.  `RB x r` : `x` has a representation with at most `r` nonzero rows, certified by column steps
`x = 2y + B_j` (`1 ≤ j ≤ r`, `RB y j`) from `RB 0 r`.

* `RB_sound`    : `RB x r` ⟹ a non-increasing representation of `x` with all rows `≥ 1`, at most `r` rows.
* `RB_complete` : any such representation ⟹ `RB x r`.
* `member_iff_RB` : `(∃ c, InA c x) ↔ ∃ r, RB x r`.
* `CERT21RB`, `relaxedCoverage_of_CERT21RB` : the coverage reduction with `RB` certificates (equivalent to class-21 C5A).
No `sorry`, no `native_decide`, no new axioms.
-/

namespace RelaxedCollatz.Hole35Light

inductive RB : Nat → Nat → Prop
  | zero (r : Nat) : RB 0 r
  | step {x y j r : Nat} : 1 ≤ j → j ≤ r → x = 2 * y + Bq j → RB y j → RB x r

theorem RB_sound {x r : Nat} (h : RB x r) :
    ∃ (a : List Nat) (c : Nat), a.Pairwise (· ≥ ·) ∧ (∀ y ∈ a, 1 ≤ y) ∧ (∀ y ∈ a, y ≤ c) ∧ a.length ≤ r ∧
      mOf a = x := by
  induction h with
  | zero r => exact ⟨[], 0, List.Pairwise.nil, by simp, by simp, by simp, by simp [mOf]⟩
  | @step x y j r hj hjr he _ ih =>
    obtain ⟨a, c, hap, _, hac, hlen, hmo⟩ := ih
    obtain ⟨b, hbp, hb1, hbc, hblen, hbmo⟩ := column_rows hap hac hlen
    exact ⟨b, c + 1, hbp, hb1, hbc, by omega, by rw [hbmo, hmo, he]⟩

theorem RB_complete : ∀ (c : Nat) (a : List Nat), a.Pairwise (· ≥ ·) → (∀ y ∈ a, 1 ≤ y) → (∀ y ∈ a, y ≤ c) →
    ∀ r, a.length ≤ r → RB (mOf a) r := by
  intro c
  induction c with
  | zero =>
    intro a _ h1 hc r _
    have : a = [] := by
      rcases a with _ | ⟨x, t⟩
      · rfl
      · have := h1 x (by simp); have := hc x (by simp); omega
    subst this; exact RB.zero r
  | succ c ih =>
    intro a hap h1 hc r hr
    rcases a with _ | ⟨x, t⟩
    · exact RB.zero r
    · set a := x :: t with ha
      have hlow := mOf_lower a h1
      have hmp : (a.map (· - 1)).Pairwise (· ≥ ·) := hap.map _ (fun x y hxy => Nat.sub_le_sub_right hxy 1)
      obtain ⟨a', z, hsplit, ha1, hap'⟩ := split_zeros _ hmp
      have hmo : mOf (a.map (· - 1)) = mOf a' := by rw [hsplit, mOf_split]
      have hlen' : a'.length ≤ a.length := by
        have := congrArg List.length hsplit
        simp at this; omega
      have hc' : ∀ y ∈ a', y ≤ c := by
        intro y hy
        have hy' : y ∈ a.map (· - 1) := by rw [hsplit]; exact List.mem_append_left _ hy
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy'
        have := hc u hu; omega
      have hrec := ih a' hap' ha1 hc' a.length hlen'
      refine RB.step (y := mOf a') (j := a.length) (by simp [ha]) hr ?_ hrec
      rw [hlow, hmo]

theorem member_iff_RB (x : Nat) : (∃ c, InA c x) ↔ ∃ r, RB x r := by
  constructor
  · rintro ⟨c, l, hp, hb, rfl⟩
    obtain ⟨a, z, rfl, ha1, hap⟩ := split_zeros l hp
    rw [mOf_split]
    exact ⟨a.length, RB_complete c a hap ha1 (fun y hy => hb y (List.mem_append_left _ hy)) a.length le_rfl⟩
  · rintro ⟨r, hr⟩
    obtain ⟨a, c, hap, _, hac, _, hmo⟩ := RB_sound hr
    exact ⟨c, a, hap, hac, hmo⟩

/-- CERT₂₁ with `RB` certificates (any budget). -/
def CERT21RB : Prop :=
  ∀ N : ℕ, N % 32 = 21 → ∃ m h D1 r : ℕ, 2 * 3 ^ m < D1 ∧ 2 * D1 < 7 * 3 ^ m ∧ D1 % 4 = 0 ∧
    2 * D1 + 17 * 3 ^ m + 27 * 3 ^ m * N = 2 ^ h ∧ RB (D1 / 4 - Bq m) r

theorem relaxedCoverage_of_CERT21RB (hC : CERT21RB) : ∀ n : ℕ, 0 < n → Reach n := by
  apply relaxedCoverage_of_class21
  intro N hN
  obtain ⟨m, h, D1, r, hlo, hhi, h4, heq, hRB⟩ := hC N hN
  obtain ⟨c, hc⟩ := (member_iff_RB _).mpr ⟨r, hRB⟩
  exact reach_of_C5A_at (by omega) ⟨m, h, D1, c, hlo, hhi, h4, heq, hc⟩

#print axioms RB_sound
#print axioms RB_complete
#print axioms member_iff_RB
#print axioms relaxedCoverage_of_CERT21RB

end RelaxedCollatz.Hole35Light
