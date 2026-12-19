import SimVal
import SimBits
import SimFilter

namespace Simmons

/-- Replace the two conclusions of the valuation estimate by inequalities
    between small exponents only. No factorial is computed in this test. -/
private theorem forcePrime_of_alt {x k r p t e B : ℕ}
    (hx : 2 ≤ x) (hp : Nat.Prime p) (ht : t ≤ k)
    (cap : x^k < 2^B) (kb : k ≤ B)
    (forced : t * (e * p.log2 - ((4 * B).log2 + 1)) > B * max 1 ((p-1)/2))
    (alt : (r ∣ e ∧ p^e ∣ x^r) ∨ p^e ≤ 4*k*x^(max 1 ((p-1)/2))) :
    r ∣ e ∧ k * (e * p.log2) ≤ B * r := by
  let w := e * p.log2
  let d := max 1 ((p-1)/2)
  let c := (4 * B).log2 + 1
  have low : 2^w ≤ p^e := by
    unfold w
    rw [Nat.mul_comm, Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.log2_self_le hp.ne_zero) _
  have cross (a : ℕ) : (x^a)^k ≤ 2^(B*a) := by
    rw [← Nat.pow_mul, Nat.mul_comm a k, Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_le_pow_left cap.le _
  rcases alt with ⟨hr, h⟩ | h
  · refine ⟨hr, (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ?_⟩
    change 2^(k*w) ≤ 2^(B*r)
    rw [Nat.mul_comm k w, Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_left
      (low.trans (Nat.le_of_dvd (Nat.pow_pos (by omega : 0 < x)) h)) _) (cross r)
  · have hi : 2^w ≤ 2^c * x^d := by
      have hc : 4*k ≤ 2^c :=
        Nat.le_trans (Nat.mul_le_mul_left 4 kb) Nat.lt_log2_self.le
      exact low.trans (h.trans (Nat.mul_le_mul_right _ hc))
    have hw : k*w ≤ k*c + B*d := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      calc
        _ = (2^w)^k := by rw [Nat.mul_comm k w, Nat.pow_mul]
        _ ≤ (2^c * x^d)^k := Nat.pow_le_pow_left hi _
        _ = (2^c)^k * (x^d)^k := Nat.mul_pow _ _ _
        _ ≤ (2^c)^k * 2^(B*d) := Nat.mul_le_mul_left _ (cross d)
        _ = _ := by rw [Nat.pow_add 2 (k*c) (B*d), Nat.mul_comm k c, Nat.pow_mul 2 c k]
    have lower := Nat.mul_le_mul_right (w-c) ht
    rw [Nat.mul_sub k w c] at lower
    change t*(w-c) > B*d at forced
    omega


/-- A threshold t no larger than k forces the p-part of the factorial
    to be in the smaller power, giving two restrictions on the exponents. -/
theorem forcePrime {n x k r p t : ℕ} {plus : Bool}
    (hn : 1 ≤ n) (hx : 2 ≤ x) (hr : 1 ≤ r) (hk : 2*r ≤ k)
    (he : Eqn n x k r plus) (hp : Nat.Prime p) (ht : t ≤ k)
    (forced : t * (vpF n p * p.log2 - ((4 * (1 + n * (n.log2+1))).log2 + 1)) >
      (1 + n * (n.log2+1)) * max 1 ((p-1)/2)) :
    r ∣ vpF n p ∧ k * (vpF n p * p.log2) ≤ (1 + n * (n.log2+1)) * r := by
  obtain ⟨cap,kb⟩ := powCap hn hx hr hk he
  apply forcePrime_of_alt hx hp ht cap kb forced
  rw [vpF_eq n p hp]
  exact onePrime hn hx hr hk he p hp

#print axioms forcePrime
end Simmons
