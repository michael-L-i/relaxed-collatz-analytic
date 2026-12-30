import Attempts.hole35.CoinMixDiscard

/-! Adjacent variation of the actual coin tables. -/

namespace RelaxedCollatz.Hole35Light.Sparse.Coin
open Finset Mix
noncomputable section

theorem law_full (l k m : ℕ) :
    law (l+k) m = full m k l (words k) := by
  funext a
  rw [law,full,append_sum]

def sliced (k B t s : ℕ) :=
  ((words k).filter (keep k B t)).filter (fun w => ones w = s)

theorem split_prefix (m k l B t : ℕ) :
    law (l+k) m = (fun a =>
      (∑ s ∈ range (t+1), full m k l (sliced k B t s) a) +
      full m k l (discarded k B t) a) := by
  rw [law_full]
  funext a
  unfold full sliced discarded
  rw [← sum_div,← add_div]
  congr 1
  have maps : ∀ w ∈ (words k).filter (keep k B t), ones w ∈ range (t+1) :=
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
    rw [sum_sub_distrib,← sum_div,sum_add_distrib,sum_add_distrib]
    ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) le_rfl)


theorem finite_bound {m k l B t : ℕ} {P ε : ℝ}
    (hk : 3^(m+1) ≤ 2*2^k) (hk' : 2^k ≤ 3^(m+1)) (ht : t ≤ m) (hb : 0 < B)
    (hP : 0 ≤ P) (he : 0 ≤ ε) (hpeak : 2*((B:ℝ)+1) ≤ P^2)
    (decay : ∀ s ≤ t, ∀ z : ℂ, z^(3^(m-s+1)) = 1 → z^(3^(m-s)) ≠ 1 → ‖poly l z‖ ≤ ε) :
    deviation (3^m) (law (l+k) (m+1)) ≤
      ((t:ℝ)+1) * (ε * P) + 2*((3/2:ℝ)^k/2^t + k/(B:ℝ)) := by
  rw [split_prefix (m+1) k l B t]
  apply (deviation_sum_add _ _ (fun s => full (m+1) k l (sliced k B t s)) _).trans
  apply add_le_add _ (discarded_bound m k l B t hb)
  have bd (s : ℕ) (hs : s ∈ range (t+1)) :
      deviation (3^m) (full (m+1) k l (sliced k B t s)) ≤ ε * P := by
    have hs' := Nat.le_of_lt_succ (mem_range.mp hs)
    refine group_bound ?_ ?_ ?_ hk (hs'.trans ht) hP he hpeak (decay s hs')
    · exact fun _ hw => (mem_filter.mp (mem_filter.mp hw).1).1
    · exact fun _ hw => (mem_filter.mp hw).2
    · exact fun _ hw => (mem_filter.mp (mem_filter.mp hw).1).2.2.trans (Nat.mul_le_mul_right _ hk')
  exact (sum_le_sum bd).trans_eq (by simp)

#print axioms finite_bound
end
end RelaxedCollatz.Hole35Light.Sparse.Coin
