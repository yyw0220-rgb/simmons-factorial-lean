module
public import SimHeight
import OAI.NumberTheory.Beal.Numerics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/- The finite interval uses only powers of two bracketing primorials.
   The certificate is kept separate for an explicit axiom audit. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Simmons
open OAI.NumberTheory.Beal.Cyclic Real

private lemma halfLog {n : ℕ} (l : 2 ^ ((n/2)*1400/1000) ≤ primorial (n/2)) :
    0.485 * (n:ℝ) - 2 ≤ log (primorial (n/2)) := by
  have u : (2:ℝ) ^ ((n/2)*1400/1000) ≤ primorial (n/2) := by exact_mod_cast l
  have t := Real.log_le_log (by positivity) u
  rw [Real.log_pow] at t
  have v : 7 * n ≤ 10 * ((n/2)*1400/1000) + 20 := by omega
  have w : 7 * (n:ℝ) ≤ 10 * (((n/2)*1400/1000 : ℕ):ℝ) + 20 := by exact_mod_cast v
  have z := mul_le_mul_of_nonneg_left (show (0.693:ℝ) ≤ log 2 by beal_num)
    (Nat.cast_nonneg (α := ℝ) ((n/2)*1400/1000))
  linarith only [w,t,z,Nat.cast_nonneg (α := ℝ) n]

private lemma fullLog {n : ℕ} (u : primorial n ≤ 2 ^ (n*1442/1000)) :
    log (primorial n) ≤ 1.001 * (n:ℝ) := by
  have h : (primorial n : ℝ) ≤ 2 ^ (n*1442/1000) := by exact_mod_cast u
  have t := Real.log_le_log (by exact_mod_cast primorial_pos n) h
  rw [Real.log_pow] at t
  have v := Nat.div_mul_le_self (n*1442) 1000
  have w : ((n*1442/1000 : ℕ):ℝ) * 1000 ≤ (n:ℝ) * 1442 := by exact_mod_cast v
  have z := mul_le_mul_of_nonneg_left (show log 2 ≤ (0.694:ℝ) by beal_num)
    (Nat.cast_nonneg (α := ℝ) (n*1442/1000))
  linarith only [w,t,z,Nat.cast_nonneg (α := ℝ) n]

public theorem sharp_of_global (hg : Global Shape.Local)
    (pc : ∀ {n : ℕ}, 4096 ≤ n → n ≤ 1000000 →
      2 ^ (n*1400/1000) ≤ primorial n ∧ primorial n ≤ 2 ^ (n*1442/1000))
    {n X : ℕ} (hx : 0 < X)
    (lo : n.factorial ∣ X*(X+1))
    (hi : ∀ p : ℕ, p.Prime → p ∣ X*(X+1) → p ≤ n) : n < 32768 := by
  have hcap := cutoff_of_global hg hx lo hi
  by_contra! hn
  have u := fullLog (pc (n:=n) (by omega) (by omega)).2
  have l := halfLog (n:=n) (pc (n:=n/2) (by omega) (by omega)).1
  have hnr : (32768:ℝ) ≤ n := by exact_mod_cast hn
  have hlog := le_trans (by beal_num : (10.39:ℝ) ≤ log 32768)
    (Real.log_le_log (by norm_num) hnr)
  obtain ⟨T, hT⟩ := primorial_dvd_primorial (Nat.div_le_self n 2)
  have ht : 0 < T := by
    have hp := primorial_pos n
    rw [hT] at hp
    exact Nat.pos_of_mul_pos_left hp
  have eq : log (primorial n) = log (primorial (n/2)) + log T := by
    have hp : (0:ℝ) < primorial (n/2) := by exact_mod_cast primorial_pos (n/2)
    rw [hT,Nat.cast_mul,Real.log_mul hp.ne' (by positivity)]
  have cost : 0.928 * log (primorial n) + 0.536 * log T ≤ 1.21 * n + 2 := by
    linarith only [u,l,eq,hnr]
  refine obstruction ?_ ht hlog (by omega) cost ?_ hg hx lo hi
  · intro p hp low upper
    have hd := hp.dvd_primorial_iff.mpr upper
    rw [hT] at hd
    exact (hp.dvd_mul.mp hd).resolve_left (fun hd' => not_le.mpr low (hp.dvd_primorial_iff.mp hd'))
  · linarith only [hnr]

#print axioms sharp_of_global
end Simmons

