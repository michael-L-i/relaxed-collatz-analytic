import Attempts.hole35.PairPath

/-! A completely dark interval forces divisibility at its first state. -/
namespace RelaxedCollatz.Hole35Light.ReverseFourier.PairState
noncomputable section

def DarkRun (x : PairState) : List (Fin 5) → Prop
  | [] => x.white = false
  | i :: w => x.white = false ∧ DarkRun (advance x i) w

theorem dark_first {x : PairState} {v : List (Fin 5)} (h : DarkRun x v) :
    x.white = false := by
  cases v with
  | nil => exact h
  | cons i w => exact (show _ ∧ _ from h).1

theorem dark_extent {x : PairState} {v : List (Fin 5)} {m : ℕ} {a : ℤ}
    (root : x.z^(2^m) = 1) (ha : x.Centered m a) (nz : a ≠ 0)
    (live : v.length < x.pairs) (dark : DarkRun x v) : (9:ℤ)^v.length ∣ a := by
  induction v generalizing x m a with
  | nil => simp
  | cons i v ih =>
    rw [List.length_cons] at live ⊢
    rw [DarkRun] at dark
    have small := small_of_dark ha (by omega) dark.1
    have le : i.val ≤ m := by
      by_contra! h
      have := pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) (by omega : m ≤ 4)
      have pos := abs_pos.mpr nz
      norm_num at this
      omega
    have e : (x.advance i).z^(2^(m-i.val)) = 1 := by
      simp only [advance,← pow_mul,← pow_add,Nat.add_sub_of_le le,root]
    have p : (x.advance i).phase^(2^(m-i.val)) = 1 := by
      unfold phase
      rw [← pow_mul,mul_comm,pow_mul,e,one_pow]
    obtain ⟨b,hb⟩ := centered_exists p
    have eq := dark_step (by omega : 2 ≤ x.pairs)
      (show x.Centered (m-i.val+i.val) a by rw [Nat.sub_add_cancel le]; exact ha)
      hb dark.1 (dark_first dark.2)
    rw [pow_succ',← eq]
    exact mul_dvd_mul_left _ (ih e hb (by omega) (by simp [advance]; omega) dark.2)

#print axioms dark_extent
end
end RelaxedCollatz.Hole35Light.ReverseFourier.PairState
