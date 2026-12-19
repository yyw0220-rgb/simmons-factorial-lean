import Simmons

/-!
기호 정의를 펼친 정리의 별도 점검. 아래 두 명제의 문장에는 Eqn, Nine, Six,
상한 보조정리, 계산기 또는 그 출력에 대한 가정이 없다.
원문제와 확장형에서 음수 부호는 덧셈으로 옮겨 쓴다.
-/
namespace ReaderCheck

theorem allCases {n x k r : ℕ} {plus : Bool}
    (hn : 1 ≤ n) (hx : 2 ≤ x) (hr : 1 ≤ r) (hk : 2*r ≤ k) :
    (if plus then n.factorial = x^k + x^r else n.factorial + x^r = x^k) ↔
    (n = 2 ∧ x = 2 ∧ k = 2 ∧ r = 1 ∧ plus = false) ∨
    (n = 3 ∧ x = 3 ∧ k = 2 ∧ r = 1 ∧ plus = false) ∨
    (n = 3 ∧ x = 2 ∧ k = 3 ∧ r = 1 ∧ plus = false) ∨
    (n = 4 ∧ x = 3 ∧ k = 3 ∧ r = 1 ∧ plus = false) ∨
    (n = 5 ∧ x = 5 ∧ k = 3 ∧ r = 1 ∧ plus = false) ∨
    (n = 6 ∧ x = 9 ∧ k = 3 ∧ r = 1 ∧ plus = false) ∨
    (n = 3 ∧ x = 2 ∧ k = 2 ∧ r = 1 ∧ plus = true) ∨
    (n = 5 ∧ x = 2 ∧ k = 7 ∧ r = 3 ∧ plus = false) ∨
    (n = 6 ∧ x = 3 ∧ k = 6 ∧ r = 2 ∧ plus = false) :=
  Simmons.extended hn hx hr hk

theorem simmonsCases {n x k : ℕ} (hn : 1 ≤ n) (hx : 1 ≤ x) (hk : 1 ≤ k) :
    n.factorial + x = x^k ↔
    (n = 2 ∧ x = 2 ∧ k = 2) ∨ (n = 3 ∧ x = 3 ∧ k = 2) ∨
    (n = 3 ∧ x = 2 ∧ k = 3) ∨ (n = 4 ∧ x = 3 ∧ k = 3) ∨
    (n = 5 ∧ x = 5 ∧ k = 3) ∨ (n = 6 ∧ x = 9 ∧ k = 3) :=
  Simmons.original hn hx hk

/-- 양의 부호가 가능한 경우를 따로 분리한다. -/
theorem positiveSign {n x k r : ℕ}
    (hn : 1 ≤ n) (hx : 2 ≤ x) (hr : 1 ≤ r) (hk : 2*r ≤ k) :
    n.factorial = x^k + x^r ↔ n = 3 ∧ x = 2 ∧ k = 2 ∧ r = 1 := by
  simpa using (allCases (plus := true) hn hx hr hk)

/-- 2r ≤ k를 지우면 실제로 새 해가 생긴다. -/
theorem boundaryExample :
    2*3 > (5 : ℕ) ∧ (4 : ℕ).factorial + 2^3 = 2^5 := by decide +kernel

#check @allCases
#check @simmonsCases
#check @positiveSign
#print axioms allCases
#print axioms simmonsCases
#print axioms positiveSign
#print axioms boundaryExample
#print axioms brocard_global
#print axioms Simmons.small128
#print axioms Simmons.block_sound
#print axioms Simmons.cutoff_sharp

end ReaderCheck
