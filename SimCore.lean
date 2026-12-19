import SimDefs
import Mathlib.Data.Nat.Prime.Factorial

namespace Simmons

/-- Raising x^r to x^s (s = k-r) does not introduce any new prime divisor. -/
private theorem transfer {n x s r y : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s)
    (hf : n.factorial = x^r * y) :
    n.factorial ∣ x^s * y ∧ (∀ p : ℕ, p.Prime → p ∣ x^s * y → p ≤ n) := by
  constructor
  · rw [hf]
    exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow x hrs) y
  · intro p hp h
    apply hp.dvd_factorial.mp
    rw [hf]
    rcases hp.dvd_mul.mp h with h | h
    · have hx : x ∣ x^r := by simpa only [Nat.pow_one] using Nat.pow_dvd_pow x hr
      exact Nat.dvd_mul_right_of_dvd (Nat.dvd_trans (hp.dvd_of_dvd_pow h) hx) _
    · exact Nat.dvd_mul_left_of_dvd h _

/-- The product of two positive neighbours has exactly the prime support
of n!, each prime having at least its factorial multiplicity. -/
theorem neighbours {n x k r : ℕ} {plus : Bool}
    (hx : 2 ≤ x) (hr : 1 ≤ r) (hk : 2*r ≤ k) (he : Eqn n x k r plus) :
    ∃ X : ℕ, 0 < X ∧ n.factorial ∣ X*(X+1) ∧
      (∀ p : ℕ, p.Prime → p ∣ X*(X+1) → p ≤ n) := by
  let s := k - r
  have hrs : r ≤ s := by unfold s; omega
  have hx' : 1 < x^s := Nat.one_lt_pow (by omega) hx
  have hp : x^k = x^r * x^s := by rw [← Nat.pow_add, show r+s = k by unfold s; omega]
  cases plus with
  | false =>
    change n.factorial + x^r = x^k at he
    have hf : n.factorial = x^r * (x^s - 1) := by
      rw [Nat.mul_sub, Nat.mul_one, ← hp, ← he, Nat.add_sub_cancel]
    refine ⟨x^s - 1, by omega, ?_⟩
    rw [Nat.sub_add_cancel (show 1 ≤ x^s by omega), Nat.mul_comm (x^s - 1) (x^s)]
    exact transfer hr hrs hf
  | true =>
    change n.factorial = x^k + x^r at he
    have hf : n.factorial = x^r * (x^s + 1) := by
      rw [Nat.mul_add, Nat.mul_one, ← hp, he]
    exact ⟨x^s, by omega, transfer hr hrs hf⟩

/-- Check the nine displayed solutions by reduction. -/
theorem nine_sound {n x k r : ℕ} {plus : Bool} (h : Nine n x k r plus) :
    Eqn n x k r plus := by
  rcases h with h | h | h | h | h | h | h | h | h
  all_goals
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
    rfl

theorem extended_of_bounds
    (cutoff : ∀ {n X : ℕ}, 0 < X → n.factorial ∣ X*(X+1) →
      (∀ p : ℕ, p.Prime → p ∣ X*(X+1) → p ≤ n) → n < 1000000)
    (fin : ∀ {n x k r : ℕ} {plus : Bool}, 1 ≤ n → 2 ≤ x → 1 ≤ r →
      2*r ≤ k → Eqn n x k r plus → n < 1000000 → Nine n x k r plus)
    {n x k r : ℕ} {plus : Bool}
    (hn : 1 ≤ n) (hx : 2 ≤ x) (hr : 1 ≤ r) (hk : 2*r ≤ k) :
    Eqn n x k r plus ↔ Nine n x k r plus := by
  refine ⟨fun he => ?_, nine_sound⟩
  obtain ⟨X,hX,lo,hi⟩ := neighbours hx hr hk he
  exact fin hn hx hr hk he (cutoff hX lo hi)

/-- The original problem allows x = 1 and k = 1. Both are impossible
because the factorial is positive. -/
theorem original_of_extended
    (ext : ∀ {n x k r : ℕ} {plus : Bool}, 1 ≤ n → 2 ≤ x → 1 ≤ r →
      2*r ≤ k → (Eqn n x k r plus ↔ Nine n x k r plus))
    {n x k : ℕ} (hn : 1 ≤ n) (hx : 1 ≤ x) (hk : 1 ≤ k) :
    n.factorial + x = x^k ↔ Six n x k := by
  by_cases h1 : x = 1
  · subst x
    simp [Six, Nat.factorial_ne_zero]
  by_cases h2 : k = 1
  · subst k
    simp [Six, Nat.factorial_ne_zero]
  have hx2 : 2 ≤ x := by omega
  have hk2 : 2*1 ≤ k := by omega
  simpa [Eqn, Nine, Six] using ext (plus := false) hn hx2 (by decide : 1 ≤ 1) hk2

#print axioms neighbours
#print axioms nine_sound
#print axioms extended_of_bounds
#print axioms original_of_extended

end Simmons

