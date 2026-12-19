import Mathlib.Data.Nat.Choose.Factorization

namespace Simmons

/-- Divide repeatedly, stopping at zero. Each step adds one term of Legendre's sum. -/
private def vpLoop (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, n =>
    if n = 0 then 0 else
      let q := n / p
      q + vpLoop p d q

/-- Valuation of n! at a prime p, without materialising n!.  The number of
    divisions is bounded by the binary logarithm, independently of p. -/
def vpF (n p : ℕ) : ℕ := vpLoop p n.log2 n

private theorem vpLoop_eq (p d n : ℕ) :
    vpLoop p d n = ∑ i ∈ Finset.Ico 1 (d+1), n / p ^ i := by
  induction d generalizing n with
  | zero => simp [vpLoop]
  | succ d ih =>
    by_cases hz : n = 0
    · subst n
      simp [vpLoop]
    rw [vpLoop, if_neg hz]
    change n / p + vpLoop p d (n / p) = _
    rw [ih, Finset.sum_eq_sum_Ico_succ_bot (show 1 < d+1+1 by omega)
        (fun i => n / p^i), Nat.pow_one]
    rw [← Finset.sum_Ico_add' (fun i => n / p^i) 1 (d+1) 1]
    simp only [Nat.pow_succ', Nat.div_div_eq_div_mul]

theorem vpF_eq (n p : ℕ) (hp : Nat.Prime p) :
    vpF n p = n.factorial.factorization p := by
  have bound : Nat.log p n < n.log2+1 :=
    Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero _) (Nat.lt_of_lt_of_le
      Nat.lt_log2_self (Nat.pow_le_pow_left hp.two_le _))
  rw [vpF, vpLoop_eq, Nat.factorization_factorial hp bound]

#print axioms vpF_eq
end Simmons
