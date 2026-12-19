import SimCore
import SimRatio

namespace Simmons

/-- Conditional assembly lemma. The separate final file supplies both proofs. -/
theorem joinBounds
    (hc : ∀ {n X : ℕ}, 0 < X → n.factorial ∣ X*(X+1) →
      (∀ p : ℕ, p.Prime → p ∣ X*(X+1) → p ≤ n) → n < 32768)
    (hf : ∀ {n x k r : ℕ} {plus : Bool}, 1 ≤ n → 2 ≤ x → 1 ≤ r → 2*r ≤ k →
      Eqn n x k r plus → n < 32768 → Nine n x k r plus)
    {n x k r : ℕ} {plus : Bool}
    (hn : 1 ≤ n) (hx : 2 ≤ x) (hr : 1 ≤ r) (hk : 2*r ≤ k) :
    Eqn n x k r plus ↔ Nine n x k r plus := by
  refine ⟨fun he => ?_, nine_sound⟩
  obtain ⟨X,hX,lo,hi⟩ := neighbours hx hr hk he
  exact hf hn hx hr hk he (hc hX lo hi)

theorem threeMax {n x k : ℕ} (h : Six n x k) : k ≤ 3 := by
  rcases h with h | h | h | h | h | h <;> rcases h with ⟨_,_,rfl⟩ <;> decide

theorem sevenMax {n x k r : ℕ} {plus : Bool} (h : Nine n x k r plus) :
    n ≤ 6 ∧ x ≤ 9 ∧ k ≤ 7 ∧ r ≤ 3 := by
  rcases h with h|h|h|h|h|h|h|h|h
  all_goals
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩
    decide

#print axioms joinBounds
#print axioms threeMax
#print axioms sevenMax
end Simmons
