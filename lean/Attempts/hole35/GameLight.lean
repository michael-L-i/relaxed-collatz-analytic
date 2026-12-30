import Attempts.hole35.DualLight

/-!
# Track `hole35`, scoped attack round 47 (A574): game G and a verified decision procedure for the row-count cap

Game G (rounds 90–113 of this track, `src/agent30_deficit1.py`): positions `Z = 2q − 1`, a cap `n`; a move picks
`1 ≤ k ≤ n` and goes to `(Z − 3^k)/2` with cap `k` (in the script the new position must again be odd, i.e.
`Z − 3^k ≡ 2 (mod 4)`; here a move may land on an odd `W`, from which there is no move and no win); `Z = −1` wins.  With `W = Z + 1 = 2q` the move is
`W + 1 = 3^k + 2 W'`.

* `G_iff_RA`   : `G n (2q) ⟺ RA n q` (winning with cap `n` ⟺ a row representation with at most `n` rows): the column
  recursion `RA_col` in game coordinates.
* `colA`, `colA_iff` : a fuel-bounded test deciding `RA n q` for `q ≤ fuel`.
* a `decide`-checked table of the least winning cap for `q ≤ 80`, equal to the array `m` of `src/agent30_deficit1.py`.
-/

namespace RelaxedCollatz.Hole35Light

/-- Game G in the coordinate `W = Z + 1`. -/
inductive G : ℕ → ℕ → Prop
  | win (n : ℕ) : G n 0
  | move {n k W W' : ℕ} : 1 ≤ k → k ≤ n → W + 1 = 3 ^ k + 2 * W' → G k W' → G n W

theorem G_to_RA {n W : ℕ} (h : G n W) : ∃ q, W = 2 * q ∧ RA n q := by
  induction h with
  | win n => exact ⟨0, rfl, [], Nat.zero_le _, List.Pairwise.nil, rfl⟩
  | @move n k W W' h1 hkn he _ ih =>
    obtain ⟨q', rfl, hq'⟩ := ih
    have hB := two_Bq k
    exact ⟨Bq k + 2 * q', by omega, (RA_col n _).mpr (Or.inr ⟨k, q', h1, hkn, hq', rfl⟩)⟩

theorem RA_to_G : ∀ (q n : ℕ), RA n q → G n (2 * q) := by
  intro q
  induction q using Nat.strongRecOn with
  | _ q ih =>
    intro n h
    rcases (RA_col n q).mp h with h0 | ⟨k, q', hk1, hkn, hq', he⟩
    · rw [h0]; exact G.win n
    · have hB := two_Bq k
      have hBk : 1 ≤ Bq k := Nat.le_trans hk1 (le_Bq k)
      exact G.move hk1 hkn (by omega) (ih q' (by omega) k hq')

/-- **Game G ⟺ row representations.** -/
theorem G_iff_RA (n q : ℕ) : G n (2 * q) ↔ RA n q := by
  constructor
  · intro h
    obtain ⟨q', he, hq'⟩ := G_to_RA h
    have : q = q' := by omega
    rw [this]; exact hq'
  · exact RA_to_G q n

/-- Fuel-bounded test for `RA n q`, following the column recursion. -/
def colA : ℕ → ℕ → ℕ → Bool
  | 0, _, q => decide (q = 0)
  | f + 1, n, q => decide (q = 0) ||
      (List.range (n + 1)).any fun k =>
        decide (1 ≤ k ∧ Bq k ≤ q ∧ (q - Bq k) % 2 = 0) && colA f k ((q - Bq k) / 2)

theorem colA_sound : ∀ (f n q : ℕ), colA f n q = true → RA n q := by
  intro f
  induction f with
  | zero =>
    intro n q h
    simp only [colA, decide_eq_true_eq] at h
    exact (RA_col n q).mpr (Or.inl h)
  | succ f ih =>
    intro n q h
    simp only [colA, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, List.mem_range] at h
    rcases h with h | ⟨k, hk, ⟨h1, h2, h3⟩, h4⟩
    · exact (RA_col n q).mpr (Or.inl h)
    · exact (RA_col n q).mpr (Or.inr ⟨k, (q - Bq k) / 2, h1, by omega, ih _ _ h4, by omega⟩)

theorem colA_complete : ∀ (f n q : ℕ), q ≤ f → RA n q → colA f n q = true := by
  intro f
  induction f with
  | zero =>
    intro n q hq _
    have : q = 0 := by omega
    subst this
    simp [colA]
  | succ f ih =>
    intro n q hq hA
    simp only [colA, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, List.mem_range]
    rcases (RA_col n q).mp hA with h0 | ⟨k, q', h1, hkn, hq', rfl⟩
    · exact Or.inl h0
    · right
      have hBk : 1 ≤ Bq k := Nat.le_trans h1 (le_Bq k)
      have e : (Bq k + 2 * q' - Bq k) / 2 = q' := by omega
      refine ⟨k, by omega, ⟨h1, by omega, by omega⟩, ?_⟩
      rw [e]
      exact ih k q' (by omega) hq'

/-- **Decision procedure** for the row-count cap. -/
theorem colA_iff {f n q : ℕ} (hf : q ≤ f) : colA f n q = true ↔ RA n q :=
  ⟨colA_sound f n q, colA_complete f n q hf⟩

/-- Least winning cap `≤ 6` (99 if none), by the verified test. -/
def leastCap (q : ℕ) : ℕ :=
  match (List.range 7).find? (fun n => colA 81 n q) with
  | some n => n
  | none => 99

/-- The array `m` of `src/agent30_deficit1.py` (least winning cap; its value 255 for "no win" written as `99`) for `q = 0..80`. -/
example : (List.range 81).map leastCap =
    [0, 1, 99, 1, 2, 99, 2, 1, 99, 99, 2, 99, 2, 3, 99, 1, 2, 99, 2, 3, 99, 3, 99, 99, 2, 3, 99, 3, 2, 99, 99, 1, 99, 3, 2,
     99, 2, 3, 99, 3, 2, 99, 4, 3, 99, 3, 4, 99, 4, 3, 99, 3, 2, 99, 4, 3, 99, 99, 99, 99, 2, 3, 99, 1, 4, 99, 2, 3, 99,
     3, 4, 99, 2, 99, 99, 3, 2, 99, 4, 3, 99] := by
  decide

#print axioms G_iff_RA
#print axioms colA_iff

end RelaxedCollatz.Hole35Light
