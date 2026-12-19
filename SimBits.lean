import SimDefs

namespace Simmons

/-- In the negative case the lower power is at most half the leading power.
    We use the same bound for both signs. -/
theorem powCap {n x k r : ℕ} {plus : Bool}
    (hn : 1 ≤ n) (hx : 2 ≤ x) (hr : 1 ≤ r) (hk : 2*r ≤ k)
    (he : Eqn n x k r plus) :
    x^k < 2^(1 + n * (n.log2+1)) ∧ k ≤ 1 + n * (n.log2+1) := by
  have bound : x^k ≤ 2*n.factorial := by
    cases plus with
    | false =>
      change n.factorial + x^r = x^k at he
      have small : 2*x^r ≤ x^k := by
        calc
          _ ≤ x*x^r := Nat.mul_le_mul_right _ hx
          _ = x^(r+1) := Nat.pow_succ'.symm
          _ ≤ x^k := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    | true =>
      change n.factorial = x^k + x^r at he
      omega
  have upper : x^k < 2^(1 + n*(n.log2+1)) := by
    calc
      _ ≤ 2*n.factorial := bound
      _ ≤ 2*(n^n) := Nat.mul_le_mul_left _ n.factorial_le_pow
      _ < 2*((2^(n.log2+1))^n) :=
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left Nat.lt_log2_self (by omega)) (by decide)
      _ = _ := by rw [← Nat.pow_mul, Nat.mul_comm (n.log2+1), Nat.pow_add, Nat.pow_one]
  exact ⟨upper, Nat.le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.lt_of_le_of_lt (Nat.pow_le_pow_left hx _) upper))⟩

#print axioms powCap
end Simmons
