import SimDefs
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic

namespace Simmons
namespace Filter

/-- Among two neighbours of z, the smaller p-part divides their difference 2. -/
private theorem twoParts {p z : ℕ} (hp : p.Prime) (hz : 1 < z) :
    p ^ (padicValNat p (z+1) + padicValNat p (z-1)) ≤ 2 * (z+1) := by
  haveI : Fact p.Prime := ⟨hp⟩
  let a := padicValNat p (z+1)
  let b := padicValNat p (z-1)
  have ha : p^a ∣ z+1 := pow_padicValNat_dvd
  have hb : p^b ∣ z-1 := pow_padicValNat_dvd
  have h₂ : p^(min a b) ∣ 2 := by
    have hu := Nat.dvd_trans (Nat.pow_dvd_pow p (min_le_left a b)) ha
    have hv := Nat.dvd_trans (Nat.pow_dvd_pow p (min_le_right a b)) hb
    have h := Nat.dvd_sub hu hv
    rwa [show z+1 - (z-1) = 2 by omega] at h
  have hm : p^(max a b) ≤ z+1 := by
    rcases le_total a b with hab | hab
    · rw [max_eq_right hab]
      exact Nat.le_trans (Nat.le_of_dvd (by omega) hb) (by omega)
    · rw [max_eq_left hab]
      exact Nat.le_of_dvd (by omega) ha
  change p^(a+b) ≤ _
  rw [show a+b = min a b + max a b by omega, Nat.pow_add]
  exact Nat.mul_le_mul (Nat.le_of_dvd (by decide) h₂) hm

/-- LTE on a square.  The case p = 2 is separated explicitly. -/
private theorem squareLift {p z s : ℕ} (hp : p.Prime) (hz : 1 < z) (hs : 1 ≤ s)
    (hnd : ¬p ∣ z) (hfer : p ≠ 2 → p ∣ z^2 - 1) :
    padicValNat p (z^(2*s)-1) =
      padicValNat p (z+1) + padicValNat p (z-1) + padicValNat p s := by
  haveI : Fact p.Prime := ⟨hp⟩
  by_cases h₂ : p = 2
  · subst p
    have h := padicValNat.pow_two_sub_one hz hnd (show 2*s ≠ 0 by omega) (even_two_mul s)
    rw [padicValNat.mul (by decide : (2:ℕ) ≠ 0) (by omega : s ≠ 0),
        padicValNat.self (by decide : 1 < (2:ℕ))] at h
    omega
  · have hu : 1 < z^2 := Nat.one_lt_pow (by decide) hz
    have h := padicValNat.pow_sub_pow (hp.odd_of_ne_two h₂) hu (hfer h₂)
      (fun ht => hnd (hp.dvd_of_dvd_pow ht)) (by omega : s ≠ 0)
    have him : z^2 - 1 = (z+1)*(z-1) := by simpa using Nat.pow_two_sub_pow_two z 1
    rw [Nat.one_pow, ← Nat.pow_mul, him,
      padicValNat.mul (by omega : z+1 ≠ 0) (by omega : z-1 ≠ 0)] at h
    exact h

/-- A prime power dividing either x^s − 1 or x^s + 1 is at most
4*s*x^d for d = max 1 ((p−1)/2). -/
private theorem unitBound {p x s y e : ℕ}
    (hp : p.Prime) (hx : 2 ≤ x) (hs : 1 ≤ s)
    (hnd : ¬p ∣ x) (hy : y+1 = x^s ∨ y = x^s+1) (he : p^e ∣ y) :
    p^e ≤ 4*s*x^(max 1 ((p-1)/2)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  let d := max 1 ((p-1)/2)
  let z := x^d
  have hd : 1 ≤ d := le_max_left _ _
  have hz : 1 < z := Nat.one_lt_pow (by omega : d ≠ 0) hx
  have hdz : ¬p ∣ z := fun h => hnd (hp.dvd_of_dvd_pow h)
  have hdv : p^e ∣ z^(2*s) - 1 := by
    have h₁ : p^e ∣ (x^s)^2 - 1^2 := by
      rw [Nat.pow_two_sub_pow_two]
      rcases hy with hy | hy
      · apply Nat.dvd_mul_left_of_dvd
        rwa [← hy, Nat.add_sub_cancel]
      · apply Nat.dvd_mul_right_of_dvd
        rwa [← hy]
    have h₂ := Nat.dvd_trans h₁
      (Nat.pow_sub_pow_dvd_pow_sub_pow (x^s) 1 (Nat.dvd_mul_right 2 d))
    rw [Nat.one_pow, ← Nat.pow_mul, show s*(2*d) = d*(2*s) by ac_rfl, Nat.pow_mul x d] at h₂
    exact h₂
  have hfer : p ≠ 2 → p ∣ z^2 - 1 := by
    intro h₂
    have hp2 := hp.two_le
    have hmod := hp.eq_two_or_odd
    have hd' : d*2 = p-1 := by unfold d; omega
    unfold z
    rw [← Nat.pow_mul, hd']
    exact Nat.dvd_of_mod_eq_zero
      (Nat.pow_card_sub_one_sub_one_mod_card hp (hp.coprime_iff_not_dvd.mpr hnd).symm)
  have ht : 1 < z^(2*s) := Nat.one_lt_pow (by omega) hz
  have hl := (padicValNat_dvd_iff_le (by omega : z^(2*s)-1 ≠ 0)).mp hdv
  rw [squareLift hp hz hs hdz hfer] at hl
  refine Nat.le_trans (Nat.pow_le_pow_right hp.pos hl) ?_
  rw [Nat.pow_add]
  have hm := Nat.mul_le_mul (twoParts hp hz)
    (Nat.le_of_dvd (show 0 < s from hs) (pow_padicValNat_dvd (p := p)))
  refine Nat.le_trans hm ?_
  have h4 : 2*(z+1) ≤ 4*z := by omega
  exact (Nat.mul_le_mul_right s h4).trans_eq (show 4*z*s = 4*s*z by ac_rfl)

end Filter

/-- One-prime filter, valid without any restriction on n or p. -/
theorem onePrime {n x k r : ℕ} {plus : Bool} (_hn : 1 ≤ n) (hx : 2 ≤ x) (hr : 1 ≤ r)
    (hk : 2*r ≤ k) (he : Eqn n x k r plus) (p : ℕ) (hp : Nat.Prime p) :
    (r ∣ n.factorial.factorization p ∧ p^(n.factorial.factorization p) ∣ x^r) ∨
      p^(n.factorial.factorization p) ≤ 4*k*x^(max 1 ((p-1)/2)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  let s := k-r
  have hs : 1 ≤ s := by unfold s; omega
  have hs' : s ≤ k := Nat.sub_le _ _
  have hpw : x^k = x^r * x^s := by rw [← Nat.pow_add, show r+s = k by unfold s; omega]
  have hparts : ∃ y : ℕ, (y+1 = x^s ∨ y = x^s+1) ∧ n.factorial = x^r * y := by
    cases plus with
    | false =>
      change n.factorial + x^r = x^k at he
      have hx' : 1 < x^s := Nat.one_lt_pow (by omega) hx
      refine ⟨x^s - 1, Or.inl (by omega), ?_⟩
      rw [Nat.mul_sub, Nat.mul_one, ← hpw, ← he, Nat.add_sub_cancel]
    | true =>
      change n.factorial = x^k + x^r at he
      refine ⟨x^s + 1, Or.inr rfl, ?_⟩
      rw [Nat.mul_add, Nat.mul_one, ← hpw, he]
  obtain ⟨y,hy,hf⟩ := hparts
  have hy0 : y ≠ 0 := by
    intro hy0
    rw [hy0, Nat.mul_zero] at hf
    exact Nat.factorial_ne_zero n hf
  have hv : n.factorial.factorization p = r * padicValNat p x + padicValNat p y := by
    rw [hf, Nat.factorization_def _ hp, padicValNat.mul
      (Nat.pow_pos (by omega : 0 < x)).ne' hy0, padicValNat.pow]
  by_cases h : p ∣ x
  · left
    have hxs : p ∣ x^s := Nat.dvd_trans h (by simpa using Nat.pow_dvd_pow x hs)
    have hny : ¬p ∣ y := by
      intro hyes
      apply hp.not_dvd_one
      rcases hy with hy | hy
      · exact (Nat.dvd_add_iff_right hyes).mpr (hy.symm ▸ hxs)
      · exact (Nat.dvd_add_iff_right hxs).mpr (hy ▸ hyes)
    rw [hv, padicValNat.eq_zero_of_not_dvd hny, Nat.add_zero]
    exact ⟨Nat.dvd_mul_right _ _, by rw [← padicValNat.pow]; exact pow_padicValNat_dvd⟩
  · right
    have hpy : p^(n.factorial.factorization p) ∣ y := by
      rw [hv, padicValNat.eq_zero_of_not_dvd h, Nat.mul_zero, Nat.zero_add]
      exact pow_padicValNat_dvd
    exact (Filter.unitBound hp hx hs h hy hpy).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hs'))

#print axioms onePrime

end Simmons

