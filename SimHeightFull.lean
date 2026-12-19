import SimSharp
import SimPrim
import SimGlobal

namespace Simmons

/-- Excludes all n ≥ 32768, with the prime-product interval certified by SimPrim. -/
theorem cutoff_sharp {n X : ℕ} (hx : 0 < X)
    (lo : n.factorial ∣ X*(X+1))
    (hi : ∀ p : ℕ, p.Prime → p ∣ X*(X+1) → p ≤ n) : n < 32768 :=
  sharp_of_global brocard_global @primorial_bounds hx lo hi

#print axioms cutoff_sharp
end Simmons
