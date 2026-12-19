import SimRoot

namespace Simmons

/-- A uniform bound for the possible displacement x^r. -/
def radMargin (f : ℕ) : ℕ := 1 <<< ((f.log2+3)/2)

/-- The pivot is an untrusted hint. Both inequalities are checked exactly,
reusing its p-th power for either choice of bracket. -/
def radCheck (f p : ℕ) : Bool :=
  let y := rootPivot f p
  let a := y^p
  let d := radMargin f
  if a ≤ f then decide (a + d < f ∧ f + d < (y+1)^p)
  else decide ((y-1)^p + d < f ∧ f + d < a)

private theorem radMargin_bound {n x k r : ℕ} {plus : Bool}
    (hx : 2 ≤ x) (hr : 1 ≤ r) (hk : 2*r ≤ k) (he : Eqn n x k r plus) :
    x^r ≤ radMargin n.factorial := by
  have small : 2*x^r ≤ x^k := by
    calc
      _ ≤ x*x^r := Nat.mul_le_mul_right _ hx
      _ = x^(r+1) := Nat.pow_succ'.symm
      _ ≤ x^k := Nat.pow_le_pow_right (by omega) (by omega)
  have upper : x^k ≤ 2*n.factorial := by
    cases plus with
    | false =>
      change n.factorial + x^r = x^k at he
      omega
    | true =>
      change n.factorial = x^k + x^r at he
      omega
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    (x^r)^2 = x^(2*r) := by rw [← Nat.pow_mul, Nat.mul_comm r]
    _ ≤ x^k := Nat.pow_le_pow_right (by omega) hk
    _ ≤ 2*n.factorial := upper
    _ ≤ 2*(2^(n.factorial.log2+1)) := Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_log2_self)
    _ = 2^(n.factorial.log2+2) := Nat.pow_succ'.symm
    _ ≤ 2^(((n.factorial.log2+3)/2)*2) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (radMargin n.factorial)^2 := by
      rw [radMargin, Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_mul]

private theorem radBracket {f p : ℕ} (hp : 3 ≤ p) (hc : radCheck f p = true) :
    ∃ y : ℕ, y^p + radMargin f < f ∧ f + radMargin f < (y+1)^p := by
  let y := rootPivot f p
  simp only [radCheck] at hc
  split at hc
  · exact ⟨y, of_decide_eq_true hc⟩
  · rename_i hgt
    have h : 1 ≤ y := by
      change ¬ y^p ≤ f at hgt
      by_contra! hz
      rw [show y = 0 by omega, Nat.zero_pow (by omega)] at hgt
      omega
    refine ⟨y-1, ?_⟩
    rw [Nat.sub_add_cancel h]
    exact of_decide_eq_true hc

/-- A single check excludes all multiples k of p, both signs, all 2r ≤ k. -/
theorem radCheck_no {n x k r p : ℕ} {plus : Bool}
    (hx : 2 ≤ x) (hr : 1 ≤ r) (hk : 2*r ≤ k) (he : Eqn n x k r plus)
    (hp : 3 ≤ p) (hd : p ∣ k) (hc : radCheck n.factorial p = true) : False := by
  obtain ⟨y, hlo, hhi⟩ := radBracket hp hc
  have hm := radMargin_bound hx hr hk he
  obtain ⟨s, h⟩ := hd
  have hpow : x^k = (x^s)^p := by rw [h, Nat.mul_comm p, Nat.pow_mul]
  have close : x^k ≤ n.factorial + radMargin n.factorial ∧
      n.factorial ≤ x^k + radMargin n.factorial := by
    cases plus with
    | false =>
      change n.factorial + x^r = x^k at he
      omega
    | true =>
      change n.factorial = x^k + x^r at he
      omega
  rw [hpow] at close
  rcases le_or_gt (x^s) y with hle | hlt
  · have := Nat.pow_le_pow_left hle p
    omega
  · have := Nat.pow_le_pow_left (show y+1 ≤ x^s from hlt) p
    omega

#print axioms radCheck_no
end Simmons
