import Mathlib
namespace Independent
def allowed (x y : Nat) : Prop :=
  Nat.lt Nat.zero x ∧ Nat.lt Nat.zero y ∧
  (y = Nat.succ (Nat.mul (Nat.succ (Nat.succ (Nat.succ Nat.zero))) x) ∨
   x = Nat.add y y)
def claim : Prop := ∀ x : Nat, Nat.lt Nat.zero x →
  Relation.ReflTransGen allowed x (Nat.succ Nat.zero)
end Independent
