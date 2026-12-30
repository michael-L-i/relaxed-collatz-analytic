import Attempts.hole35.MixDiscard

namespace RelaxedCollatz.Hole35Light.Mix
open Finset ReverseWord ReverseWord.Selected ReverseFourier
noncomputable section

theorem append_sum (l k : ℕ) (g : Word → ℝ) :
    ∑ v ∈ allWords (l+k), g v = ∑ w ∈ allWords k, ∑ u ∈ allWords l, g (u++w) := by
  induction l generalizing g with
  | zero => simp [allWords]
  | succ l ih =>
    rw [Nat.succ_add,branch_sum,ih]
    apply sum_congr rfl
    intro w _
    rw [branch_sum]
    rfl

theorem law_as_group (d m : ℕ) : law allWords id d m = group m d (allWords d) := by
  funext a
  unfold law hits group point
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem law_full (l k m : ℕ) :
    law allWords id (l+k) m = full m k l (allWords k) := by
  rw [law_as_group]
  funext a
  rw [group,full,append_sum]

def sliced (k B t s : ℕ) :=
  ((allWords k).filter (keep k B t)).filter (fun w => bits w = s)

theorem split_prefix (m k l B t : ℕ) :
    law allWords id (l+k) m = (fun a =>
      (∑ s ∈ range (t+1), full m k l (sliced k B t s) a) +
      full m k l (discarded k B t) a) := by
  rw [law_full]
  funext a
  unfold full sliced discarded
  rw [← sum_div,← add_div]
  congr 1
  have maps : ∀ w ∈ (allWords k).filter (keep k B t), bits w ∈ range (t+1) :=
    fun _ hw => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hw).2.1)
  rw [sum_fiberwise_of_maps_to maps, sum_filter_add_sum_filter_not]

theorem deviation_sum_add (N t : ℕ) (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ) :
    deviation N (fun a => (∑ i ∈ range t, f i a) + g a) ≤
      (∑ i ∈ range t, deviation N (f i)) + deviation N g := by
  unfold deviation
  conv_rhs => rw [sum_comm,← sum_add_distrib]
  apply sum_le_sum
  intro a _
  have e : diff N (fun a => (∑ i ∈ range t, f i a) + g a) a =
      (∑ i ∈ range t, diff N (f i) a) + diff N g a := by
    unfold diff
    rw [sum_sub_distrib,← sum_div,sum_add_distrib]
    ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) le_rfl)


theorem finite_bound {m k l B t : ℕ} {P ε : ℝ}
    (hk : 2^(m+1) ≤ 3*3^k) (hk' : 3^k ≤ 2^(m+1)) (ht : t ≤ m) (hb : 0 < B)
    (hP : 0 ≤ P) (he : 0 ≤ ε) (hpeak : 3*((B:ℝ)+1) ≤ P^2)
    (decay : ∀ s ≤ t, ∀ z : ℂ, z^(2^(m-s)) = -1 → ‖poly l z‖ ≤ ε) :
    deviation (2^m) (law allWords id (l+k) (m+1)) ≤
      ((t:ℝ)+1) * (ε * P) + ((7/3:ℝ)^k/2^t + 1/B) := by
  rw [split_prefix (m+1) k l B t]
  apply (deviation_sum_add _ _ (fun s => full (m+1) k l (sliced k B t s)) _).trans
  apply add_le_add _ (discarded_bound m k l B t hb)
  have bd (s : ℕ) (hs : s ∈ range (t+1)) :
      deviation (2^m) (full (m+1) k l (sliced k B t s)) ≤ ε * P := by
    have hs' := Nat.le_of_lt_succ (mem_range.mp hs)
    refine group_bound ?_ ?_ ?_ hk (hs'.trans ht) hP he hpeak (decay s hs')
    · exact fun _ hw => (mem_filter.mp (mem_filter.mp hw).1).1
    · exact fun _ hw => (mem_filter.mp hw).2
    · exact fun _ hw => (mem_filter.mp (mem_filter.mp hw).1).2.2.trans (Nat.mul_le_mul_right _ hk')
  exact (sum_le_sum bd).trans_eq (by simp)

#print axioms finite_bound
end
end RelaxedCollatz.Hole35Light.Mix
