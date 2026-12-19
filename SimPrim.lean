module

public import Mathlib.NumberTheory.Primorial
meta import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Log

/-!
Exact integer bounds on the primorial. A forward loop computes p(n)
incrementally, using mathlib's decidable predicate Nat.Prime. The two
comparisons of bit lengths imply inequalities of natural numbers.
-/
namespace Simmons

private def primStep (m a : ℕ) : ℕ := if m.Prime then a*m else a

private lemma primStep_correct (m : ℕ) :
    primStep (m+1) (primorial m) = primorial (m+1) := by
  simp only [primorial, Finset.prod_filter, Finset.prod_range_succ]
  by_cases h : (m+1).Prime <;> simp only [primStep, h, ↓reduceIte, mul_one]

private def primLoop (m a : ℕ) : ℕ → Bool
  | 0 => true
  | r+1 =>
    let b := primStep (m+1) a
    (decide (m+1 < 4096) ||
      (decide ((m+1)*1400 / 1000 ≤ b.log2) &&
       decide (b.log2 < (m+1)*1442 / 1000))) &&
       primLoop (m+1) b r

private theorem primLoop_correct (r m : ℕ) (hc : primLoop m (primorial m) r = true)
    (n : ℕ) (hn : 4096 ≤ n) (hl : m < n) (hu : n ≤ m+r) :
    2 ^ (n * 1400 / 1000) ≤ primorial n ∧ primorial n ≤ 2 ^ (n * 1442 / 1000) := by
  induction r generalizing m with
  | zero => omega
  | succ r ih =>
    simp only [primLoop, primStep_correct, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at hc
    rcases hc with ⟨cur,rest⟩
    rcases Nat.eq_or_lt_of_le hl with he | ht
    · subst n
      rcases cur with hlt | ⟨hlo,hhi⟩
      · omega
      · rw [Nat.log2_eq_log_two] at hlo hhi
        exact ⟨Nat.pow_le_of_le_log (primorial_ne_zero _) hlo,
          (Nat.lt_pow_of_log_lt (by decide : 1 < 2) hhi).le⟩
    · exact ih (m+1) rest ht (by omega)

private theorem primLoop_verified : primLoop 0 1 1000000 = true := by native_decide

public theorem primorial_bounds {n : ℕ} (hn : 4096 ≤ n) (hm : n ≤ 1000000) :
    2 ^ (n * 1400 / 1000) ≤ primorial n ∧ primorial n ≤ 2 ^ (n * 1442 / 1000) := by
  exact primLoop_correct 1000000 0 (by rw [primorial_zero]; exact primLoop_verified)
    n hn (by omega) (by omega)

#print axioms primorial_bounds
end Simmons
