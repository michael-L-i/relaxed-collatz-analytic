import RelaxedCollatz.ClosedForm

/-!
# The relaxed 2-adic sieve checker

Executable definitions of the descent-sieve certificate checker of track `direct`
(`Attempts/direct/Sieve.lean`), shared with track `limitset`.  A certificate is a list of levels;
at level `h` every still-uncovered class `c mod 2^h` is either kept (code `0`) or covered by a
staircase word (code `w > 0`, decoded by `wordList`) accepted by `entryOK`.  `check certs K R`
runs the certificate from the single class `0 mod 1` and compares the residual list at level `K`
with `R`.  Soundness (`sieve_sound`) and the `-1` obstruction (`sieve_never_closes`) are proved in
`Attempts/direct/Sieve.lean`.
-/

namespace RelaxedCollatz.Sieve

/-- Non-increasing check. -/
def noninc : List ℕ → Bool
  | a :: b :: t => decide (b ≤ a) && noninc (b :: t)
  | _ => true

theorem noninc_pairwise : ∀ l : List ℕ, noninc l = true → l.Pairwise (· ≥ ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: t, h => by
    simp only [noninc, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := noninc_pairwise (b :: t) h.2
    refine List.Pairwise.cons ?_ ih
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact le_trans (List.rel_of_pairwise_cons ih hx) h.1

/-- Decode a word code: drop the top sentinel bit, read bits from the bottom;
bit `1` = tripling (recorded with the current number of halvings), bit `0` = halving. -/
def decode : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, acc => acc
  | fuel + 1, w, j, acc =>
    if w ≤ 1 then acc
    else if w % 2 = 1 then decode fuel (w / 2) j (j :: acc)
    else decode fuel (w / 2) (j + 1) acc

def wordList (w : ℕ) : List ℕ := decode 128 w 0 []

/-- The least `n ≥ 2` with `n ≡ c mod 2^h`, for `c < 2^h`. -/
def lb (h c : ℕ) : ℕ := if c < 2 then c + 2 ^ h else c

/-- A covering entry for the class `c mod 2^h`. -/
def entryOK (h c : ℕ) (l : List ℕ) : Bool :=
  noninc l && l.all (fun x => decide (x ≤ h)) && decide (3 ^ l.length < 2 ^ h) &&
    decide ((3 ^ l.length * c + cOf l) % 2 ^ h = 0) &&
    decide (cOf l < (2 ^ h - 3 ^ l.length) * lb h c)

/-- Lifts of the classes `U mod 2^h` to classes mod `2^(h+1)`. -/
def lifts (h : ℕ) (U : List ℕ) : List ℕ := U.flatMap (fun r => [r, r + 2 ^ h])

/-- Process one level: candidates `cs` (classes mod `2^h`) against codes `ws`. -/
def stepOK (h : ℕ) : List ℕ → List ℕ → Option (List ℕ)
  | [], [] => some []
  | c :: cs, w :: ws =>
    match stepOK h cs ws with
    | none => none
    | some U => if w = 0 then some (c :: U) else if entryOK h c (wordList w) then some U else none
  | _, _ => none

/-- Run the whole certificate. -/
def run : ℕ → List ℕ → List (List ℕ) → Option (ℕ × List ℕ)
  | h, U, [] => some (h, U)
  | h, U, ws :: rest =>
    match stepOK (h + 1) (lifts h U) ws with
    | none => none
    | some U' => run (h + 1) U' rest

/-- Boolean checker for a certificate. -/
def check (certs : List (List ℕ)) (K : ℕ) (R : List ℕ) : Bool :=
  match run 0 [0] certs with
  | some (k, U) => decide (k = K) && decide (U = R)
  | none => false

theorem stepOK_keeps {h c : ℕ} (hbad : ∀ l, entryOK h c l = false) :
    ∀ (cs ws U : List ℕ), stepOK h cs ws = some U → c ∈ cs → c ∈ U
  | [], [], U, _, hm => by simp at hm
  | c' :: cs, w :: ws, U, hst, hm => by
    simp only [stepOK] at hst
    split at hst
    · simp at hst
    · rename_i U' hU'
      split at hst
      · simp only [Option.some.injEq] at hst
        subst hst
        rcases List.mem_cons.mp hm with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (stepOK_keeps hbad cs ws U' hU' hm)
      · split at hst
        · rename_i hok
          rcases List.mem_cons.mp hm with rfl | hm
          · rw [hbad] at hok; simp at hok
          · simp only [Option.some.injEq] at hst
            subst hst
            exact stepOK_keeps hbad cs ws U' hU' hm
        · simp at hst
  | [], _ :: _, _, hst, _ => by simp [stepOK] at hst
  | _ :: _, [], _, hst, _ => by simp [stepOK] at hst

end RelaxedCollatz.Sieve
