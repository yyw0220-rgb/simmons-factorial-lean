import SimDefs

namespace Simmons

/-- The sign fixes which of the two consecutive candidates can work. -/
theorem rootLimit {n x k r y : ℕ} {plus : Bool} (hx : 2 ≤ x) (hr : 1 ≤ r)
    (hk : 2*r ≤ k) (he : Eqn n x k r plus)
    (lo : y^k ≤ n.factorial) (hi : n.factorial < (y+1)^k) :
    x = (if plus then y else y+1) := by
  have hk0 : k ≠ 0 := by omega
  have hk1 : k-1 ≠ 0 := by omega
  have hxr : x^r ≤ x^(k-1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hxk : x^k = x^(k-1)*x :=
    (congrArg (fun t => x^t) (show k = (k-1)+1 by omega)).trans (Nat.pow_succ _ _)
  cases plus with
  | true =>
    change n.factorial = x^k + x^r at he
    have u : x < y+1 := (Nat.pow_lt_pow_iff_left hk0).mp (by omega)
    have v : n.factorial < (x+1)^k := by
      calc
        n.factorial = x^k + x^r := he
        _ ≤ x^(k-1) * (x+1) := by rw [Nat.mul_add, Nat.mul_one, ← hxk]; omega
        _ < (x+1)^(k-1) * (x+1) := Nat.mul_lt_mul_of_pos_right
          (Nat.pow_lt_pow_left (Nat.lt_succ_self x) hk1) (by omega)
        _ = _ := by rw [← Nat.pow_succ, show (k-1).succ = k by omega]
    have w : y < x+1 := (Nat.pow_lt_pow_iff_left hk0).mp (Nat.lt_of_le_of_lt lo v)
    have e : y = x := by omega
    exact e.symm
  | false =>
    change n.factorial + x^r = x^k at he
    have xp : 0 < x^r := Nat.pow_pos (by omega)
    have u : y < x := (Nat.pow_lt_pow_iff_left hk0).mp (by omega)
    have v : (x-1)^k + x^r < x^k := by
      have ht : (x-1)^k < x^(k-1)*(x-1) := by
        have q := Nat.mul_lt_mul_of_pos_right
          (Nat.pow_lt_pow_left (show x-1 < x by omega) hk1) (show 0 < x-1 by omega)
        rwa [← Nat.pow_succ, show (k-1).succ = k by omega] at q
      have ht' : x^(k-1)*(x-1) + x^(k-1) = x^k := by
        rw [← Nat.mul_succ, show (x-1).succ = x by omega, ← hxk]
      omega
    have w : x-1 < y+1 := (Nat.pow_lt_pow_iff_left hk0).mp (by omega)
    have e : x = y+1 := by omega
    exact e


/-- An interval certificate excluding every lower exponent r and both signs. -/
theorem rootGap {n x k r y : ℕ} {plus : Bool}
    (hx : 2 ≤ x) (hr : 1 ≤ r) (hk : 2*r ≤ k) (he : Eqn n x k r plus)
    (hgap : y^k + y^(k/2) < n.factorial ∧ n.factorial + (y+1)^(k/2) < (y+1)^k) :
    False := by
  have a := rootLimit (y := y) hx hr hk he (by omega) (by omega)
  have b : x^r ≤ x^(k/2) := Nat.pow_le_pow_right (by omega) (by omega)
  cases plus with
  | true =>
    change n.factorial = x^k + x^r at he
    change x = y at a
    subst x
    omega
  | false =>
    change n.factorial + x^r = x^k at he
    change x = y+1 at a
    subst x
    omega

/-- For k=2 both signs amount to the same product y*(y+1). -/
theorem rootSquare {n x k r y : ℕ} {plus : Bool}
    (hx : 2 ≤ x) (hr : 1 ≤ r) (hk : 2*r ≤ k) (he : Eqn n x k r plus)
    (h2 : k = 2)
    (hc : y^2 ≤ n.factorial ∧ n.factorial < (y+1)^2 ∧ y^2 + y ≠ n.factorial) :
    False := by
  subst k
  have h1 : r = 1 := by omega
  subst r
  have a := rootLimit (y := y) hx hr hk he hc.1 hc.2.1
  apply hc.2.2
  cases plus with
  | true =>
    change n.factorial = x^2 + x^1 at he
    change x = y at a
    subst x
    rw [Nat.pow_one] at he
    exact he.symm
  | false =>
    change n.factorial + x^1 = x^2 at he
    change x = y+1 at a
    subst x
    rw [Nat.pow_one, Nat.pow_two, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one] at he
    rw [Nat.pow_two]
    omega

#print axioms rootSquare
#print axioms rootLimit
#print axioms rootGap

end Simmons
