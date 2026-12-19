module
public import PrimeBook
/-
시먼스 방정식. n!과 같은 소인수를 가진 임의의 배수에 대한 연속인수 상계.

The oriented estimate and the prime-sum comparison used below are due to
Florent Tariolle, A Lean Proof of the Brocard–Ramanujan Conjecture,
arXiv:2612.26449v1, Lemmas 3–4 (HeightBridge and PrimeBook, rev. 72a35d0).
The input is generalized here: instead of 4 A J = n!, we require n! ∣ A J
and that every prime divisor of A J is at most n.  The numerical lower
bound comes from a single term of the exponential series.
-/
import all PrimeBook
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Analysis.Complex.Exponential
import OAI.NumberTheory.Beal.Numerics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Brocard
open Real

namespace Simmons
variable {n A J : ℕ}

private lemma multiplicity (h : PrimitiveSum A J 1) (lo : n.factorial ∣ A * J)
    {p k : ℕ} (hp : p.Prime) (hk : p*k ≤ n) :
    k ≤ A.factorization p + J.factorization p := by
  have hAJ := mul_ne_zero h.a_pos.ne' h.b_pos.ne'
  have hle := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero n) hAJ).mpr lo p
  rw [Nat.factorization_mul h.a_pos.ne' h.b_pos.ne'] at hle
  exact (fac_ge hp hk).trans hle

/-- The only primes with multiplicity one lie strictly above n/2. -/
private lemma supportCosts {T : ℕ} (htop : ∀ p : ℕ, p.Prime → n/2 < p → p ≤ n → p ∣ T) (htp : 0 < T)
    (h : PrimitiveSum A J 1) (lo : n.factorial ∣ A * J)
    (hi : ∀ p : ℕ, p.Prime → p ∣ A * J → p ≤ n) (p : Nat.Primes) :
    let k := A.factorization p.val + J.factorization p.val
    (0 < k → 1 ≤ (primorial n).factorization p.val) ∧
    (k = 1 → 1 ≤ T.factorization p.val) := by
  have small : 0 < A.factorization p.val + J.factorization p.val → p.val ≤ n := by
    intro ht
    apply hi p.val p.property
    apply Nat.dvd_of_factorization_pos
    rw [Nat.factorization_mul h.a_pos.ne' h.b_pos.ne']
    exact ht.ne'
  constructor
  · intro ht
    exact p.property.factorization_pos_of_dvd (primorial_ne_zero _)
      (p.property.dvd_primorial_iff.mpr (small ht))
  · intro ht
    have upper := small (by omega)
    have low : n / 2 < p.val := by
      by_contra! he
      have := multiplicity h lo p.property (k := 2) (by omega)
      omega
    exact p.property.factorization_pos_of_dvd htp.ne' (htop p.val p.property low upper)

private lemma localCost {T : ℕ} (htop : ∀ p : ℕ, p.Prime → n/2 < p → p ≤ n → p ∣ T) (htp : 0 < T)
    (h : PrimitiveSum A J 1) (lo : n.factorial ∣ A * J)
    (hi : ∀ p : ℕ, p.Prime → p ∣ A * J → p ≤ n) (p : Nat.Primes) :
    0.464 * ((A.factorization p.val : ℝ) + J.factorization p.val) -
      0.928 * (primorial n).factorization p.val -
      0.536 * T.factorization p.val -
      1.392 * (if p.val = 3 then 1 else 0) ≤
      contribution A J p + contribution J A p := by
  obtain ⟨h₁,h₂⟩ := supportCosts htop htp h lo hi p
  have hh := numerical_cost p _ _ _ h₁ h₂
  push_cast at hh
  have e : A.factorization p.val = 0 ∨ J.factorization p.val = 0 := by
    by_cases hd : p.val ∣ A
    · right
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hj
      exact p.property.not_dvd_one (h.ab.gcd_eq_one ▸ Nat.dvd_gcd hd hj)
    · exact Or.inl (Nat.factorization_eq_zero_of_not_dvd hd)
  rcases e with hz | hz <;>
    simpa [contribution, hz, show gain p true 0 = 0 from rfl,
      show gain p false 0 = 0 from rfl, add_comm] using hh

/-- Paired estimates, without assuming that the product itself is a factorial. -/
private theorem paired {T : ℕ} (htop : ∀ p : ℕ, p.Prime → n/2 < p → p ≤ n → p ∣ T) (htp : 0 < T)
    (hg : Global Shape.Local) (hn : 15 ≤ n)
    (h : PrimitiveSum A J 1) (lo : n.factorial ∣ A * J)
    (hi : ∀ p : ℕ, p.Prime → p ∣ A * J → p ≤ n) :
    0.464 * (log A + log J) ≤
      2 * (max (logHt A J 1 / 3) 10 + 2.333) +
      0.928 * log (primorial n) +
      0.536 * log (T : ℝ) + 1.392 * log 3 := by
  have h₂ := multiplicity h lo Nat.prime_two (k:=1) (by omega)
  have h₃ := multiplicity h lo Nat.prime_three (k:=5) (by omega)
  have a := height_of_global hg h h₂ h₃
  have b := height_of_global hg h.bac (by omega) (by omega)
  rw [show logHt J A 1 = logHt A J 1 by rw [logHt,logHt,max_left_comm]] at b
  have p₀ := ((HasPrimeSum.factorization A).add (HasPrimeSum.factorization J)).const_mul 0.464
  have p₁ := (HasPrimeSum.factorization (primorial n)).const_mul 0.928
  have p₂ := (HasPrimeSum.factorization T).const_mul 0.536
  have p₃ := HasPrimeSum.three.const_mul 1.392
  have sum (x y : ℕ) : HasPrimeSum (contribution x y) (primeSum (contribution x y)) :=
    ⟨finite_contribution x y, rfl⟩
  have c := OAI.NumberTheory.Beal.Cyclic.Brocard.compare
    (((p₀.sub p₁).sub p₂).sub p₃) ((sum A J).add (sum J A)) (localCost htop htp h lo hi)
  linarith only [a,b,c]


private lemma logFactor (hn : 0 < n) {a : ℝ} (hlog : a ≤ log (n : ℝ)) :
    (a-1) * (n : ℝ) ≤ log (n.factorial : ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have he := Real.log_le_log (by positivity) (Real.pow_div_factorial_le_exp (n:ℝ) hn'.le n)
  rw [Real.log_div (by positivity) hf.ne', Real.log_pow, Real.log_exp] at he
  linarith only [he, mul_le_mul_of_nonneg_left hlog hn'.le]

private lemma twoLt : log 2 ≤ 0.6932 := by beal_num
private lemma threeLt : log 3 ≤ 1.1 := by beal_num

private lemma logCosts (n : ℕ) :
    0.928 * log (primorial n) +
    0.536 * log ((n.choose (n/2) * (n+1) : ℕ) : ℝ) ≤ 1.661 * n + 4 := by
  have hp : (0:ℝ) < primorial n := by exact_mod_cast primorial_pos n
  have hc : (0:ℝ) < n.choose (n/2) := by exact_mod_cast Nat.choose_pos (Nat.div_le_self n 2)
  have a := Real.log_le_log hp (show (primorial n : ℝ) ≤ 4 ^ n by
    exact_mod_cast primorial_le_four_pow n)
  have b := Real.log_le_log hc (show (n.choose (n/2) : ℝ) ≤ 2 ^ n by
    exact_mod_cast Nat.choose_le_two_pow n (n/2))
  rw [Real.log_pow, show (4:ℝ) = 2 ^ 2 from by norm_num, Real.log_pow, show ((2:ℕ):ℝ) = 2 by norm_num] at a
  rw [Real.log_pow] at b
  have v : 0 < (n:ℝ) + 1 := by positivity
  have c := Real.log_le_sub_one_of_pos (div_pos v (by norm_num : 0 < (2:ℝ)^10))
  rw [Real.log_div v.ne' (by norm_num), Real.log_pow] at c
  norm_num at c
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.log_mul hc.ne' v.ne']
  have nn := Nat.cast_nonneg (α := ℝ) n
  linarith only [a,b,c,nn,twoLt,mul_le_mul_of_nonneg_left twoLt nn]

public theorem obstruction {T : ℕ}
    (htop : ∀ p : ℕ, p.Prime → n/2 < p → p ≤ n → p ∣ T) (htp : 0 < T)
    {a b : ℝ} (hlog : a ≤ log (n : ℝ)) (hn : 15 ≤ n)
    (hcost : 0.928 * log (primorial n) + 0.536 * log T ≤ b)
    (gap : b + 28 < (0.464 - 1/3) * ((a - 1) * n)) (hg : Global Shape.Local) {X : ℕ} (hx : 0 < X)
    (lo : n.factorial ∣ X*(X+1))
    (hi : ∀ p : ℕ, p.Prime → p ∣ X*(X+1) → p ≤ n) : False := by
  have hs : PrimitiveSum X (X+1) 1 := by
    exact ⟨hx,by omega,by omega,by simp [Nat.coprime_self_add_right],by simp,by simp,
      Or.inr (Or.inl rfl)⟩
  have pa := paired htop htp hg hn hs lo hi
  rw [logHt,max_eq_left (show 1 ≤ X+1 by omega),max_eq_right (show X ≤ X+1 by omega)] at pa
  have xp : 0 < (X:ℝ) := by exact_mod_cast hx
  have yp : 0 < ((X+1:ℕ):ℝ) := by positivity
  have e := Nat.le_of_dvd (Nat.mul_pos hx (Nat.succ_pos _)) lo
  have pb := (logFactor (by omega) hlog).trans (Real.log_le_log
    (by exact_mod_cast Nat.factorial_pos n) (Nat.cast_le.mpr e))
  rw [Nat.cast_mul, Real.log_mul xp.ne' yp.ne'] at pb
  have small : ((X+1:ℕ):ℝ) ≤ 2 * X := by exact_mod_cast (show X+1 ≤ 2*X by omega)
  have c := Real.log_le_log yp small
  rw [Real.log_mul (by norm_num) xp.ne'] at c
  rcases max_choice (log ((X+1:ℕ):ℝ) / 3) 10 with h | h <;>
    rw [h] at pa <;>
    linarith only [pa,pb,c,hcost,gap,twoLt,threeLt,Real.log_nonneg (by exact_mod_cast Nat.succ_pos X : (1:ℝ) ≤ ((X+1:ℕ):ℝ))]

public theorem cutoff_of_global (hg : Global Shape.Local) {n X : ℕ} (hx : 0 < X)
    (lo : n.factorial ∣ X*(X+1))
    (hi : ∀ p : ℕ, p.Prime → p ∣ X*(X+1) → p ≤ n) : n < 1000000 := by
  by_contra! hn
  have hnr : (1000000:ℝ) ≤ n := by exact_mod_cast hn
  have hlog := le_trans (by beal_num : (13.8:ℝ) ≤ log 1000000) (Real.log_le_log (by norm_num) hnr)
  have hc := Nat.choose_pos (Nat.div_le_self n 2)
  refine obstruction ?_ (by positivity) hlog (by omega) (logCosts n) ?_ hg hx lo hi
  · intro p hp low upper
    by_cases hbig : n - n/2 < p
    · exact dvd_mul_of_dvd_left (hp.dvd_choose low hbig upper) _
    · exact dvd_mul_of_dvd_right (show p ∣ n+1 from ⟨2,by omega⟩) _
  · linarith only [hnr]

#print axioms Simmons.cutoff_of_global
end Simmons

