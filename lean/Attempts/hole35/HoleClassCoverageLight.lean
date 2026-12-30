import Attempts.hole35.HoleClassLight

/-!
# Track `hole35`, round 121 (A648): the full conditional chain `HoleClass ⟹ RelaxedCoverage`, inside the light development

The library theorem `relaxedCoverage_of_class23` needs `import Mathlib` (2.2 GB RSS, over the memory limit), so the case
`J = 3, t = 5` is proved here directly on residues mod 8.  `Reach` is the light copy of `RelaxedCollatz.Reach`
(`CoverLight.lean`: identical constructors `one`, `double`, `third`).

* `reach_all_of_class_five` : `(∀ N, N % 8 = 5 → Reach N) → ∀ n, 0 < n → Reach n`.
  Order of the residue classes: 5; 4 (3n+1 ≡ 5); 1 (3n+1 ≡ 4); 0 (3n+1 ≡ 1); 2 (n = 2x, x ≡ 1 or 5);
  3 (3n+1 ≡ 2); 6 (3n+1 ≡ 3); 7 (3n+1 ≡ 6).
* `relaxedCoverage_of_holeClass` : `(∀ m ≥ m0, HoleClass m) → ∀ n, 0 < n → Reach n`  (the relaxed conjecture).
* `relaxedCoverage_of_lemmaT`    : the same from `LemmaTWindow`.
`HoleClass` and `LemmaTWindow` are OPEN.
-/

namespace RelaxedCollatz.Hole35Light

theorem reach_all_of_class_five (h5 : ∀ N : ℕ, N % 8 = 5 → Reach N) : ∀ n : ℕ, 0 < n → Reach n := by
  have c4 : ∀ n, 0 < n → n % 8 = 4 → Reach n := fun n hn h =>
    Reach.third hn (h5 _ (by omega))
  have c1 : ∀ n, 0 < n → n % 8 = 1 → Reach n := fun n hn h =>
    Reach.third hn (c4 _ (by omega) (by omega))
  have c0 : ∀ n, 0 < n → n % 8 = 0 → Reach n := fun n hn h =>
    Reach.third hn (c1 _ (by omega) (by omega))
  have c2 : ∀ n, 0 < n → n % 8 = 2 → Reach n := by
    intro n hn h
    have e : n = 2 * (n / 2) := by omega
    rw [e]
    apply Reach.double
    rcases (by omega : (n / 2) % 8 = 1 ∨ (n / 2) % 8 = 5) with h' | h'
    · exact c1 _ (by omega) h'
    · exact h5 _ h'
  have c3 : ∀ n, 0 < n → n % 8 = 3 → Reach n := fun n hn h =>
    Reach.third hn (c2 _ (by omega) (by omega))
  have c6 : ∀ n, 0 < n → n % 8 = 6 → Reach n := fun n hn h =>
    Reach.third hn (c3 _ (by omega) (by omega))
  have c7 : ∀ n, 0 < n → n % 8 = 7 → Reach n := fun n hn h =>
    Reach.third hn (c6 _ (by omega) (by omega))
  intro n hn
  rcases (by omega : n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7)
    with hr | hr | hr | hr | hr | hr | hr | hr
  · exact c0 n hn hr
  · exact c1 n hn hr
  · exact c2 n hn hr
  · exact c3 n hn hr
  · exact c4 n hn hr
  · exact h5 n hr
  · exact c6 n hn hr
  · exact c7 n hn hr

/-- **The relaxed conjecture from the classification of class-five window holes.** -/
theorem relaxedCoverage_of_holeClass (m0 : ℕ) (hK : ∀ m, m0 ≤ m → HoleClass m) : ∀ n : ℕ, 0 < n → Reach n :=
  reach_all_of_class_five (fun N hN => reach_of_holeClass m0 hK N hN)

/-- **The relaxed conjecture from the translation box.** -/
theorem relaxedCoverage_of_lemmaT (m0 : ℕ) (hT : ∀ m, m0 ≤ m → LemmaTWindow m) : ∀ n : ℕ, 0 < n → Reach n :=
  reach_all_of_class_five (fun N hN => reach_of_lemmaT m0 hT N hN)

#print axioms reach_all_of_class_five
#print axioms relaxedCoverage_of_holeClass
#print axioms relaxedCoverage_of_lemmaT

end RelaxedCollatz.Hole35Light
