import Attempts.hole35.Selected
import Attempts.hole35.ReverseCount

/-! C-R72 §§5–6. A finite selected block can be truncated at its first
crossing and the entire mass of the retained words charged to the
resulting distinct stopped words. The stored lists are in reverse order. -/
namespace RelaxedCollatz.Hole35Light.ReverseWord.Selected
open Finset Filter
noncomputable section

theorem num_append (u w : Word) :
    num (u ++ w) = 3 ^ u.length * num w + 2 ^ bits w * num u := by
  have hb (v : Word) : bits (v ++ w) = bits w + bits v := by
    induction v <;> simp_all [bits, add_assoc]
  induction u with
  | nil => simp [num]
  | cons i u ih =>
    rw [List.cons_append, num, ih, hb, List.length_cons, pow_succ, pow_add, num]
    ring

/-- First crossing of bit cost N, keeping the final digit explicit. -/
theorem cross {N : ℕ} (hn : 0 < N) (v : Word) (hv : N ≤ bits v) :
    ∃ (u : Word) (i : Fin 3) (w : Word), v = u ++ i :: w ∧
      bits w < N ∧ N ≤ bits (i :: w) := by
  induction v with
  | nil => simp [bits] at hv; omega
  | cons j v ih =>
    by_cases h : N ≤ bits v
    · obtain ⟨u, i, w, eq, hh⟩ := ih h
      exact ⟨j :: u, i, w, by rw [eq, List.cons_append], hh⟩
    · exact ⟨[], j, v, rfl, by omega, hv⟩

theorem truncate_div {a t : ℕ} {u w : Word} (h : bits w ≤ t)
    (hd : 2 ^ t ∣ 3 ^ (u ++ w).length * a + num (u ++ w)) :
    2 ^ bits w ∣ 3 ^ w.length * a + num w := by
  have hh := dvd_trans (pow_dvd_pow 2 h) hd
  rw [List.length_append, pow_add, num_append, ← add_assoc, mul_assoc, ← mul_add] at hh
  have hc : Nat.Coprime (2 ^ bits w) (3 ^ u.length) :=
    ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  exact hc.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr hh)

def extensions (d : ℕ) (w : Word) : Finset Word :=
  (univ : Finset (Fin (d - w.length) → Fin 3)).image (fun f => List.ofFn f ++ w)

theorem extensions_mem (u w : Word) (d : ℕ) (hd : (u ++ w).length = d) :
    u ++ w ∈ extensions d w := by
  unfold extensions
  have e : d - w.length = u.length := by rw [← hd, List.length_append]; omega
  rw [e]
  exact mem_image.mpr ⟨u.get, mem_univ _, by simp⟩

theorem extensions_card (d : ℕ) (w : Word) :
    (extensions d w).card ≤ 3 ^ (d - w.length) := by
  unfold extensions
  apply card_image_le.trans
  simp

def CutBounds (B C N : ℕ) (v : Word) : Prop :=
  N ≤ bits v ∧ ∀ (u : Word) (i : Fin 3) (w : Word),
    v = u ++ i :: w → bits w < N → N ≤ bits (i :: w) →
      (i :: w).length ≤ C * N ∧ num (i :: w) ≤ 3 ^ (i :: w).length * B

theorem charge {a B C N d : ℕ} (hn : 0 < N) (D : Finset Word)
    (hd : ∀ v ∈ D, v.length = d ∧ CutBounds B C N v ∧
      2 ^ (N + 1) ∣ 3 ^ v.length * a + num v) :
    ∃ S : Finset Word, (∀ w ∈ S, Stopped a B C N w) ∧
      (D.card : ℝ) / 3 ^ d ≤ ∑ w ∈ S, (1:ℝ) / 3 ^ w.length := by
  have cover (v) (hv : v ∈ D) : ∃ w, Stopped a B C N w ∧ w.length ≤ d ∧
      v ∈ extensions d w := by
    obtain ⟨len, ⟨hb, bound⟩, hdiv⟩ := hd v hv
    obtain ⟨u, i, w, eq, hlo, hhi⟩ := cross hn v hb
    obtain ⟨hl, hm⟩ := bound u i w eq hlo hhi
    have hle : bits (i :: w) ≤ N + 1 := by rw [bits]; omega
    subst v
    refine ⟨i :: w, ⟨hhi, hle, hl, hm, truncate_div hle hdiv⟩, ?_,
      extensions_mem _ _ _ len⟩
    rw [← len, List.length_append]; omega
  choose! f hf using cover
  let S := D.image f
  have hs (w) (hw : w ∈ S) : Stopped a B C N w ∧ w.length ≤ d := by
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
    exact ⟨(hf v hv).1, (hf v hv).2.1⟩
  refine ⟨S, fun w hw => (hs w hw).1, ?_⟩
  have sub : D ⊆ S.biUnion (extensions d) := by
    intro v hv
    exact mem_biUnion.mpr ⟨f v, mem_image_of_mem f hv, (hf v hv).2.2⟩
  have hc := ((card_le_card sub).trans card_biUnion_le).trans
    (sum_le_sum (fun w _ => extensions_card d w))
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 3 ^ d), Finset.sum_mul]
  apply (Nat.cast_le.mpr hc : (D.card : ℝ) ≤ _).trans
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro w hw
  push_cast
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity : (0:ℝ) < 3 ^ w.length),
    ← pow_add, Nat.sub_add_cancel (hs w hw).2]

/-- The mass comes from actual words of the retained cut. -/
def hits (Γ : ℕ → Finset Word) (j t a : ℕ) : Finset Word :=
  (Γ j).filter (fun w => 2 ^ t ∣ 3 ^ w.length * a + num w)

def law (Γ : ℕ → Finset Word) (d : ℕ → ℕ) (j t a : ℕ) : ℝ :=
  ((hits Γ j t a).card : ℝ) / 3 ^ d j

/-- The remaining inputs of the selected-block argument. In particular,
the identity for averages is only required at each *fixed* precision,
eventually below every retained word's bit count. -/
structure BlockData where
  Γ : ℕ → Finset Word
  d : ℕ → ℕ
  q : ℕ → ℕ
  g : ℕ → ℕ → ℝ
  p : ℝ
  K : ℝ
  B : ℕ
  C : ℕ
  hp : 0 < p
  hK : 0 ≤ K
  len : ∀ j, ∀ v ∈ Γ j, v.length = d j
  cut : ∀ N : ℕ, 0 < N → ∀ᶠ j in atTop, ∀ v ∈ Γ j, CutBounds B C N v
  period : ∀ j a b, a ≡ b [MOD 2 ^ q j] → g j a = g j b
  mass : ∀ᶠ j in atTop, p ≤ law Γ d j 0 0
  average : ∀ t a, ∀ᶠ j in atTop, avg (g j) (q j) t a = 2 ^ t * law Γ d j t a
  step : ∀ᶠ j in atTop, ∀ z, BlockStep K B g j z

theorem wordBound (b : BlockData) : WordBound := by
  obtain ⟨Q, y, hQ, hm⟩ := selected_mass b.g b.q (law b.Γ b.d) b.period b.hp b.hK
    (Nat.cast_nonneg b.B) b.mass b.average b.step
  refine ⟨Q, y, by omega, ?_⟩
  intro a _ ha
  refine ⟨b.B, b.C, b.p / 4, by exact div_pos b.hp (by norm_num), ?_⟩
  intro N hN
  have hn : 0 < N := by omega
  obtain ⟨j, hmass, hcut⟩ := ((hm a (N + 1) ha (by omega)).and (b.cut N hn)).exists
  obtain ⟨S, hS, hsum⟩ := charge (a := a) (B := b.B) (C := b.C) (d := b.d j) hn
    (hits b.Γ j (N + 1) a) (by
      intro v hv
      obtain ⟨hv', hdiv⟩ := mem_filter.mp hv
      exact ⟨b.len j v hv', hcut v hv', hdiv⟩)
  refine ⟨S, hS, ?_⟩
  have hh := hmass.trans hsum
  rw [pow_succ, div_le_iff₀ (by positivity)] at hh
  have he : (∑ w ∈ S, (2:ℝ) ^ N / 3 ^ w.length) =
      (∑ w ∈ S, (1:ℝ) / 3 ^ w.length) * 2 ^ N := by
    rw [Finset.sum_mul]
    apply sum_congr rfl
    intro w _
    ring
  rw [he]
  linarith only [hh]

#print axioms charge
#print axioms wordBound
end
end RelaxedCollatz.Hole35Light.ReverseWord.Selected
