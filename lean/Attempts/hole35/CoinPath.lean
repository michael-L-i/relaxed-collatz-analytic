import Attempts.hole35.CoinResidue
import Attempts.hole35.CoinTail

/-! Deterministic bridge between the finite pair state and the
eligible consumptions in the long-return probability bound. -/
namespace RelaxedCollatz.Hole35Light.Sparse.Coin.PairState
noncomputable section

def travel (x : PairState) (v : List (Fin 3)) := v.foldl advance x
def spent (v : List (Fin 3)) : ℕ := (v.map Fin.val).sum

theorem travel_phase (x : PairState) (v : List (Fin 3)) (hl : v.length < x.pairs) :
    (travel x v).phase^(4^v.length) = x.phase^(3^spent v) := by
  induction v generalizing x with
  | nil => simp [spent,travel]
  | cons w v ih =>
    have h : v.length < (advance x w).pairs := by
      simp only [List.length_cons] at hl
      simp only [advance]
      omega
    have hx : 2 ≤ x.pairs := by simp only [List.length_cons] at hl; omega
    rw [show travel x (w::v) = travel (advance x w) v from rfl,List.length_cons,
        pow_succ (4:ℕ),pow_mul,ih _ h,← pow_mul,mul_comm (3^spent v) 4,pow_mul,
        phase_step x hx w,← pow_mul,← pow_add]
    simp [spent]

theorem wave_iter (m p : ℕ) (a : ℤ) :
    wave m a ^ (4^p) = wave m (4^p * a) := by
  induction p with
  | zero => simp
  | succ p ih => rw [pow_succ,pow_mul,ih,wave_four,pow_succ',mul_assoc]

theorem travel_congr {m : ℕ} {a b : ℤ} {x : PairState} {v : List (Fin 3)}
    (live : v.length < x.pairs) (le : spent v ≤ m)
    (ha : x.Centered m a) (hb : (travel x v).Centered (m-spent v) b) :
    (3:ℤ)^(m-spent v) ∣ 4^v.length*b - a := by
  have h := travel_phase x v live
  rw [hb.1,ha.1,wave_iter] at h
  have g := wave_pow (m-spent v) a (spent v)
  rw [Nat.sub_add_cancel le] at g
  exact wave_congr (g.symm.trans h.symm)

theorem return_eligible {m r p R : ℕ} {u b : ℤ} {x : PairState} {v : List (Fin 3)}
    (live : v.length < x.pairs) (len : v.length = r+p)
    (le : spent v ≤ m) (short : 5*spent v ≤ 6*r)
    (ha : x.Centered m (4^r*u)) (hb : (travel x v).Centered (m-spent v) b)
    (dark : (travel x v).white = false) (ext : 4^R ∣ b) :
    eligible m r p R u (spent v) := by
  have rem (y : PairState) (w : List (Fin 3)) :
      (travel y w).pairs = y.pairs - w.length := by
    induction w generalizing y with
    | nil => simp [travel]
    | cons i w ih =>
      rw [show travel y (i::w) = travel (advance y i) w from rfl,ih]
      simp only [advance,List.length_cons]; omega
  have e := travel_congr live le ha hb
  rw [len] at e
  exact ⟨le,short,b,small_of_dark hb (by rw [rem]; omega) dark,ext,e⟩


/-- Sum over total consumptions for which even one path could return
to a long black run. The estimate includes the entire high tail. -/
theorem exceptional_totals (p : ℕ) (hp : 1 ≤ p) (ε : ℝ) (he : 0 < ε) :
    ∃ R : ℕ, 1 ≤ R ∧ ∃ n : ℕ, ∀ {m r : ℕ} {u : ℤ} {x : PairState},
      n ≤ r → ¬ (4:ℤ) ∣ u → 6*r ≤ 5*m → r+p < x.pairs →
      x.Centered m (4^r*u) → x.white = false →
      ∀ s : Finset ℕ, (∀ i ∈ s, 5*i ≤ 6*r →
        ∃ (v : List (Fin 3)) (b : ℤ), v.length = r+p ∧ spent v = i ∧
          (travel x v).Centered (m-i) b ∧ (travel x v).white = false ∧ 4^R ∣ b) →
        ∑ i ∈ s, pm (2*(r+p)) i < ε := by
  obtain ⟨R,hR,n,H⟩ := long_return_small p hp ε he
  refine ⟨R,hR,n,?_⟩
  intro m r u x hn hu hm live ha dark s hs
  apply H hn hu (small_of_dark ha (by omega) dark) s
  intro i hi h
  obtain ⟨v,b,l,rfl,hb,db,e⟩ := hs i hi h
  exact return_eligible (by omega) l (by omega) h ha hb db e

#print axioms travel_phase
#print axioms return_eligible
#print axioms exceptional_totals
end
end RelaxedCollatz.Hole35Light.Sparse.Coin.PairState
