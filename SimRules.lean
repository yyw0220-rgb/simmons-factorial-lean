import SimForce

namespace Simmons
def capBits (n : ℕ) := 1 + n * (n.log2+1)
def smallPrimes : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43]

/-- The gcd controls r and the maximum weight controls k/r. Both are
    necessary conditions even if only a subset of primes is examined. -/
def rules (n t : ℕ) : List ℕ → ℕ × ℕ
  | [] => (0,0)
  | p::ps =>
    let a := rules n t ps
    let b := capBits n
    let e := vpF n p
    let w := e*p.log2
    if t * (w - ((4*b).log2+1)) > b * max 1 ((p-1)/2)
    then (Nat.gcd e a.1, max w a.2) else a

def blocked (n t : ℕ) : Bool :=
  let a := rules n t smallPrimes
  decide (0 < a.1 ∧ capBits n * a.1 < t*a.2)

private theorem rulesSound {n x k r t : ℕ} {plus : Bool}
    (hn : 1 ≤ n) (hx : 2 ≤ x) (hr : 1 ≤ r) (hk : 2*r ≤ k)
    (he : Eqn n x k r plus) (ht : t ≤ k)
    (ps : List ℕ) (pr : ∀ p ∈ ps, Nat.Prime p) :
    r ∣ (rules n t ps).1 ∧ k * (rules n t ps).2 ≤ capBits n * r := by
  induction ps with
  | nil => simp [rules]
  | cons p ps ih =>
    obtain ⟨hd,hb⟩ := ih (fun q hq => pr q (List.mem_cons_of_mem _ hq))
    have hp := pr p (by simp)
    simp only [rules]
    split
    · rename_i hf
      obtain ⟨h1,h2⟩ := forcePrime hn hx hr hk he hp ht hf
      refine ⟨Nat.dvd_gcd h1 hd, ?_⟩
      change k * max (vpF n p * p.log2) (rules n t ps).2 ≤ _
      rcases Nat.le_total (vpF n p * p.log2) (rules n t ps).2 with h|h
      · rw [max_eq_right h]; exact hb
      · rw [max_eq_left h]; exact h2
    · exact ⟨hd, hb⟩

theorem notBlocked {n x k r t : ℕ} {plus : Bool}
    (hn : 1 ≤ n) (hx : 2 ≤ x) (hr : 1 ≤ r) (hk : 2*r ≤ k)
    (he : Eqn n x k r plus) (ht : t ≤ k) : blocked n t = false := by
  have pr : ∀ p ∈ smallPrimes, Nat.Prime p := by
    simp only [smallPrimes,List.mem_cons,List.not_mem_nil,or_false]
    intro p h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst p <;> decide
  obtain ⟨hd,hb⟩ := rulesSound hn hx hr hk he ht smallPrimes pr
  simp only [blocked, decide_eq_false_iff_not]
  rintro ⟨h1,h2⟩
  exact (not_lt_of_ge ((Nat.mul_le_mul_right _ ht).trans
    (hb.trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd h1 hd))))) h2

def testExponents : List ℕ := [3,4,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,
  71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,
  179,181,191,193,197,199,211,223,227,229,233,239,241,251]

theorem cover (k : ℕ) (h : 3 ≤ k) (b : k < 256) :
    ∃ p ∈ testExponents, 3 ≤ p ∧ p ∣ k := by
  have all : (List.range 256).all (fun a => decide (a < 3) ||
      testExponents.any (fun p => decide (3 ≤ p ∧ p ∣ a))) = true := by
    set_option maxRecDepth 5000 in
    set_option maxHeartbeats 4000000 in
    decide +kernel
  have aux := List.all_eq_true.mp all k (List.mem_range.mpr b)
  simpa only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Nat.not_lt.mpr h,
    false_or] using aux

#print axioms notBlocked
#print axioms cover
end Simmons
