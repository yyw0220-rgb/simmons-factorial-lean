import SimDefs

namespace Simmons

/-- Binary search with known root bracket [l, h). -/
private def rootBisect (f k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, l, _ => l
  | d+1, l, h =>
    let w := (l+h) >>> 1
    if w^k ≤ f then rootBisect f k d w h else rootBisect f k d l w

/-- Integer-only root candidate. Lift half of the precision at a time,
then apply a single Newton step in truncated precision.
The fuel is an upper bound on the number of stages, not a proof premise. -/
private def rootLift (k lg : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | fuel+1, f, m =>
    if m ≤ 2*lg + 8 then
      let l := 1 <<< (m-1)
      rootBisect f k (m-1) l (l+l)
    else
      let t := (m - (lg+6)) >>> 1
      let q := rootLift k lg fuel (f >>> (k*t)) (m-t)
      let v := q+1
      -- The divisor (v · 2^t)^(k−1) has (k−1)t known trailing zeros.
      let d := (f >>> ((k-1)*t)) / v^(k-1)
      (((k-1)*v <<< t) + d) / k

/-- A candidate for the floor of the kth root of f. Soundness of the
finite exclusion is checked separately using y^k ≤ f < (y+1)^k. -/
def rootPivot (f k : ℕ) : ℕ :=
  if f = 0 || k = 0 then 0 else if k = 1 then f else
    let m := f.log2/k+1
    rootLift k k.log2 m f m

/-- Correct the pivot by comparing with the proposed upper power. -/
def nearRoot (f k : ℕ) : ℕ :=
  let y := rootPivot f k
  if y^k > f then y-1 else y

end Simmons
