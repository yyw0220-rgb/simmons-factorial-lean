import Mathlib.Data.Nat.Factorial.Basic

/-!
The two signs are represented by a Boolean.  The negative sign is written
as an addition on the left so that natural subtraction never truncates.
-/
namespace Simmons

def Eqn (n x k r : ℕ) (plus : Bool) : Prop :=
  if plus then n.factorial = x^k + x^r else n.factorial + x^r = x^k

def Nine (n x k r : ℕ) (plus : Bool) : Prop :=
  (n = 2 ∧ x = 2 ∧ k = 2 ∧ r = 1 ∧ plus = false) ∨
  (n = 3 ∧ x = 3 ∧ k = 2 ∧ r = 1 ∧ plus = false) ∨
  (n = 3 ∧ x = 2 ∧ k = 3 ∧ r = 1 ∧ plus = false) ∨
  (n = 4 ∧ x = 3 ∧ k = 3 ∧ r = 1 ∧ plus = false) ∨
  (n = 5 ∧ x = 5 ∧ k = 3 ∧ r = 1 ∧ plus = false) ∨
  (n = 6 ∧ x = 9 ∧ k = 3 ∧ r = 1 ∧ plus = false) ∨
  (n = 3 ∧ x = 2 ∧ k = 2 ∧ r = 1 ∧ plus = true) ∨
  (n = 5 ∧ x = 2 ∧ k = 7 ∧ r = 3 ∧ plus = false) ∨
  (n = 6 ∧ x = 3 ∧ k = 6 ∧ r = 2 ∧ plus = false)

def Six (n x k : ℕ) : Prop :=
  (n = 2 ∧ x = 2 ∧ k = 2) ∨
  (n = 3 ∧ x = 3 ∧ k = 2) ∨
  (n = 3 ∧ x = 2 ∧ k = 3) ∨
  (n = 4 ∧ x = 3 ∧ k = 3) ∨
  (n = 5 ∧ x = 5 ∧ k = 3) ∨
  (n = 6 ∧ x = 9 ∧ k = 3)

end Simmons
