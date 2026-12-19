import SimDefs

namespace Simmons

/-- A quotient k/r that is not an integer gives just one tuple. This
    separates the genuinely two-exponent part from y = x^r substitutions. -/
theorem ratioClassification
    (ext : ∀ {n x k r : ℕ} {plus : Bool}, 1 ≤ n → 2 ≤ x → 1 ≤ r →
      2*r ≤ k → (Eqn n x k r plus ↔ Nine n x k r plus))
    {n x k r : ℕ} {plus : Bool} (hn : 1 ≤ n) (hx : 2 ≤ x) (hr : 1 ≤ r)
    (hk : 2*r ≤ k) :
    (Eqn n x k r plus ∧ ¬ r ∣ k) ↔
      n = 5 ∧ x = 2 ∧ k = 7 ∧ r = 3 ∧ plus = false := by
  constructor
  · rintro ⟨h, hno⟩
    rcases (ext hn hx hr hk).mp h with h | h | h | h | h | h | h | h | h
    all_goals
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
      first | exact False.elim (hno (by decide)) | decide
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨by rfl, by decide⟩

#print axioms ratioClassification
end Simmons
