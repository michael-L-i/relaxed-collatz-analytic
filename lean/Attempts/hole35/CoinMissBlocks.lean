import Attempts.hole35.CoinMiss
import Attempts.hole35.CoinPairLaw

/-! Split the observation window into a prefix and a new block. Every path
missing one more visit in the enlarged window either already missed the prefix
target or has a completely dark final block. -/
namespace RelaxedCollatz.Hole35Light.Sparse.Coin.PairState
open Finset
open scoped Classical
noncomputable section

theorem miss_eq_expect (h k : ℕ) (x : PairState) :
    miss white advance (fun _ => true) h k x =
      expect h (fun v => if x.visits v < k then 1 else 0) := by
  induction h generalizing x k with
  | zero => simp [miss,expect,visits,Nat.pos_iff_ne_zero]
  | succ h ih =>
    rw [miss,expect]
    apply sum_congr rfl
    intro i _
    rw [ih]
    congr 2
    funext v
    simp only [visits, Nat.lt_sub_iff_add_lt, add_comm ((x.advance i).visits v)]
    rfl

def darkTotals (x : PairState) (H L : ℕ) : Finset ℕ :=
  (range (2*H + 1)).filter fun i =>
    ∃ v w : List (Fin 3), v.length = H ∧ spent v = i ∧
      w.length = L ∧ (travel x v).visits w = 0

theorem miss_split (x : PairState) (H L k : ℕ) :
    miss white advance (fun _ => true) (H+L) (k+1) x ≤
      miss white advance (fun _ => true) H k x +
        ∑ i ∈ darkTotals x H L, pm (2*H) i := by
  rw [miss_eq_expect,miss_eq_expect,expect_append,← expect_indicator,← expect_add]
  apply expect_le
  intro v hv
  refine le_trans ?_ (expect_const L _).le
  apply expect_le
  intro w hw
  rw [visits_append]
  have mem : (travel x v).visits w = 0 → spent v ∈ darkTotals x H L :=
    fun h => mem_filter.mpr ⟨mem_range.mpr (by have := spent_bound v; omega),v,w,hv,rfl,hw,h⟩
  split_ifs <;> norm_num
  exact absurd (mem (by omega)) (by assumption)

theorem dark_miss (k : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ p n : ℕ, 1 ≤ p ∧ ∀ {m r : ℕ} {u : ℤ} {x : PairState},
      n ≤ r → ¬ (4:ℤ) ∣ u → r+p ≤ x.pairs → x.z^(3^m)=1 →
      x.Centered m (4^r*u) → x.white=false →
      miss white advance (fun _ => true) (r+p) k x < ε := by
  induction k generalizing ε with
  | zero =>
    refine ⟨1,0,le_rfl,?_⟩
    intro m r u x _ _ _ _ _ _
    rw [miss_eq_expect]
    simpa [expect_const] using he
  | succ k ih =>
    obtain ⟨p,n,hp,hprefix⟩ := ih (ε/2) (half_pos he)
    obtain ⟨R,_,N,hreturn⟩ := exceptional_totals p hp (ε/2) (half_pos he)
    refine ⟨p+(R+1),max n N,by omega,?_⟩
    intro m r u x hn hu live root ha dark
    have hm := black_precision hu ha
    have prefixBound := hprefix (by omega : n ≤ r) hu (by omega : r+p ≤ x.pairs) root ha dark
    have tailBound : ∑ i ∈ darkTotals x (r+p) (R+1), pm (2*(r+p)) i < ε/2 := by
      apply hreturn (by omega : N ≤ r) hu hm (by omega : r+p < x.pairs) ha dark
      intro i hi hle
      obtain ⟨_,v,w,hv,rfl,hw,h0⟩ := mem_filter.mp hi
      obtain ⟨b,hb⟩ := dark_return root (by omega : spent v ≤ m) (by omega) hw h0
      exact ⟨v,b,hv,rfl,hb⟩
    rw [← add_assoc r p]
    apply lt_of_le_of_lt (miss_split x (r+p) (R+1) k)
    linarith

#print axioms dark_miss

end
end RelaxedCollatz.Hole35Light.Sparse.Coin.PairState
