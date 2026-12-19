import SimRules
import SimRad
import SimGap

namespace Simmons
def squareTest (f : ℕ) : Bool :=
  let y := nearRoot f 2
  decide (y^2 ≤ f ∧ f < (y+1)^2 ∧ y^2 + y ≠ f)

def row (n f : ℕ) : Bool :=
  blocked n 256 && squareTest f &&
    testExponents.all (fun p => blocked n p || radCheck f p)

theorem rowSound {n x k r : ℕ} {plus : Bool}
    (hn : 1 ≤ n) (hx : 2 ≤ x) (hr : 1 ≤ r) (hk : 2*r ≤ k)
    (he : Eqn n x k r plus) (h : row n n.factorial = true) : False := by
  simp only [row, Bool.and_eq_true] at h
  obtain ⟨⟨big, sq⟩, rest⟩ := h
  have cap : k < 256 := by
    by_contra! hh
    rw [notBlocked hn hx hr hk he hh] at big
    contradiction
  by_cases ht : k = 2
  · unfold squareTest at sq
    exact rootSquare (y := nearRoot n.factorial 2) hx hr hk he ht (of_decide_eq_true sq)
  obtain ⟨p,hp,lower,dvd⟩ := cover k (by omega) cap
  have test := List.all_eq_true.mp rest p hp
  rw [notBlocked hn hx hr hk he (Nat.le_of_dvd (by omega) dvd), Bool.false_or] at test
  exact radCheck_no hx hr hk he lower dvd test

def checkLoop (start n f : ℕ) : ℕ → Bool
  | 0 => true
  | c+1 =>
    (decide (n < start) || row n f) && checkLoop start (n+1) ((n+1)*f) c

def block (lo hi : ℕ) : Bool := checkLoop lo 0 1 hi

theorem checkLoop_sound {n x k r : ℕ} {plus : Bool}
    (hn : 1 ≤ n) (hx : 2 ≤ x) (hr : 1 ≤ r) (hk : 2*r ≤ k)
    (he : Eqn n x k r plus) {lo : ℕ} (hl : lo ≤ n)
    (c i : ℕ) (low : i ≤ n) (high : n < i+c)
    (hc : checkLoop lo i i.factorial c = true) : False := by
  induction c generalizing i with
  | zero => omega
  | succ c ih =>
    rw [checkLoop, ← Nat.factorial_succ, Bool.and_eq_true] at hc
    by_cases h : i = n
    · subst i
      have u := hc.1
      rw [Bool.or_eq_true, decide_eq_true_eq] at u
      exact rowSound hn hx hr hk he (u.resolve_left (by omega))
    exact ih (i+1) (by omega) (by omega) hc.2

theorem block_sound {n x k r : ℕ} {plus : Bool}
    (hn : 1 ≤ n) (hx : 2 ≤ x) (hr : 1 ≤ r) (hk : 2*r ≤ k)
    (he : Eqn n x k r plus) {lo hi : ℕ} (hl : lo ≤ n) (hu : n < hi)
    (hc : block lo hi = true) : False :=
  checkLoop_sound hn hx hr hk he hl hi 0 (Nat.zero_le n) (by omega) hc

#print axioms block_sound
end Simmons
