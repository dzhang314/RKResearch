module
public import Mathlib.Data.Matrix.Basic
public import RKCert.ReviewedNative.RationalBallSecant

@[expose] public section
namespace RKResearch.Certified.RationalBallSecant

open scoped Matrix

/-- A computational candidate left inverse. Its output is never trusted
without checking the matrix-product equation in the actual certificate. -/
def inverseCandidate {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ) :
    Matrix (Fin n) (Fin n) ℚ := Id.run do
  let mut rows : Array (Array ℚ) := Array.ofFn fun i : Fin n =>
    (Array.ofFn fun j : Fin n=>Q i j) ++ (Array.ofFn fun j : Fin n=>if i=j then 1 else 0)
  for j in [:n] do
    let mut pivot := j
    for k in [j:n] do
      if (rows[k]!)[j]! ≠ 0 then
        pivot := k
        break
    let a := rows[j]!
    let b := rows[pivot]!
    rows := (rows.set! j b).set! pivot a
    let d := (rows[j]!)[j]!
    if d=0 then
      return 0
    rows := rows.set! j (rows[j]!.map (· / d))
    let u := rows[j]!
    for k in [:n] do
      if k≠j then
        let w := rows[k]!
        let d := w[j]!
        rows := rows.set! k (Array.ofFn fun l : Fin (2*n)=>w[l.val]!-d*u[l.val]!)
  return Matrix.of fun i j=>(rows[i.val]!)[n+j.val]!

end RKResearch.Certified.RationalBallSecant
