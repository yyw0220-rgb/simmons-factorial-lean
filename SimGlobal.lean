import SimHeight
import BrocardBound

namespace Simmons
theorem cutoff {n X : ℕ} (hx : 0 < X)
    (lo : n.factorial ∣ X*(X+1))
    (hi : ∀ p : ℕ, p.Prime → p ∣ X*(X+1) → p ≤ n) : n < 1000000 :=
  cutoff_of_global brocard_global hx lo hi
#print axioms Simmons.cutoff
end Simmons

