import SimFinite
import SimHeightFull
import SimConsequences

/-!
Simmons' equation and its two-exponent extension. All variables except
the sign are natural numbers. The sign convention in Eqn is
  false : n! + x^r = x^k,   true : n! = x^k + x^r.
The negative sign is written with an addition so there is no truncated subtraction.
The proof uses the external spectral theorem plus native finite decisions;
see the final axiom reports.
-/
namespace Simmons

theorem extended {n x k r : ℕ} {plus : Bool}
    (hn : 1 ≤ n) (hx : 2 ≤ x) (hr : 1 ≤ r) (hk : 2*r ≤ k) :
    Eqn n x k r plus ↔ Nine n x k r plus :=
  joinBounds @cutoff_sharp @finite hn hx hr hk

theorem original {n x k : ℕ} (hn : 1 ≤ n) (hx : 1 ≤ x) (hk : 1 ≤ k) :
    n.factorial + x = x^k ↔ Six n x k :=
  original_of_extended @extended hn hx hk

theorem no_high_power {n x k : ℕ} (hn : 1 ≤ n) (hx : 1 ≤ x) (hk : 4 ≤ k) :
    n.factorial + x ≠ x^k := by
  intro he
  have := threeMax ((original hn hx (by omega : 1 ≤ k)).mp he)
  omega

theorem non_integral_ratio {n x k r : ℕ} {plus : Bool}
    (hn : 1 ≤ n) (hx : 2 ≤ x) (hr : 1 ≤ r) (hk : 2*r ≤ k) :
    (Eqn n x k r plus ∧ ¬ r ∣ k) ↔
      n = 5 ∧ x = 2 ∧ k = 7 ∧ r = 3 ∧ plus = false :=
  ratioClassification @extended hn hx hr hk

theorem bounds {n x k r : ℕ} {plus : Bool}
    (hn : 1 ≤ n) (hx : 2 ≤ x) (hr : 1 ≤ r) (hk : 2*r ≤ k)
    (he : Eqn n x k r plus) : n ≤ 6 ∧ x ≤ 9 ∧ k ≤ 7 ∧ r ≤ 3 :=
  sevenMax ((extended hn hx hr hk).mp he)

#print Eqn
#print Nine
#print Six
#check @extended
#check @original
#check @no_high_power
#check @non_integral_ratio
#check @bounds
#print axioms extended
#print axioms original
#print axioms no_high_power
#print axioms non_integral_ratio
#print axioms bounds
end Simmons
