module

public import Init

/-! Exact core arithmetic for the two-copy double-collapse and tangent exclusion.
Polynomial/rank and p-local arguments are separate from these residue receipts. -/

@[expose] public section

namespace RKResearch.Certified.DIRK12TwoCopyTangentCore

def fac : Int := 479001600

def moment (j : Nat) : Int :=
  6 * fac / ((j+2 : Int) * (j+3 : Int) * (j+4 : Int) * (j+5 : Int))

def det3 (a b c d e f g h i : Int) : Int :=
  a * (e*i-f*h) - b * (d*i-f*g) + c * (d*h-e*g)

def hdet : Int :=
    moment 0 * det3 (moment 2) (moment 3) (moment 4)
                    (moment 3) (moment 4) (moment 5)
                    (moment 4) (moment 5) (moment 6)
  - moment 1 * det3 (moment 1) (moment 3) (moment 4)
                    (moment 2) (moment 4) (moment 5)
                    (moment 3) (moment 5) (moment 6)
  + moment 2 * det3 (moment 1) (moment 2) (moment 4)
                    (moment 2) (moment 3) (moment 5)
                    (moment 3) (moment 4) (moment 6)
  - moment 3 * det3 (moment 1) (moment 2) (moment 3)
                    (moment 2) (moment 3) (moment 4)
                    (moment 3) (moment 4) (moment 5)

def numerator : List Int := [1,-18,90,-165,99]

def orth (j : Nat) : Int :=
  numerator.zipIdx.foldl (fun n (a,i) => n + a * moment (i+j)) 0

def ytwo : Int :=
  numerator.zipIdx.foldl (fun n (a,i) =>
       n + a * (2 * fac / ((i+2 : Int) * (i+3 : Int) * (i+4 : Int)))) 0

theorem scaled_determinant : hdet * 49289264640000 = fac^4 := by decide
theorem determinant_small_primes :
    (49289264640000 : Int) = 2^12 * 3^6 * 5^4 * 7^4 * 11 := by decide
theorem four_orthogonal_moments :
    [orth 0, orth 1, orth 2, orth 3] = [0,0,0,0] := by decide
theorem scalar_y_two : ytwo * 840 = fac := by decide
theorem scalar_anchor_values : numerator.head? = some 1 ∧ numerator.sum = 7 := by decide
theorem mixed_moment_small_primes : (83160 : Int) = 2^3 * 3^3 * 5 * 7 * 11 := by decide

def forms (m n : Int) : List Int :=
  [n,m,m-n,2*m-n,5*m-2*n,5*m-3*n,5*m*m-m*n-n*n,10*m*m-10*m*n+3*n*n]

def copaidCheck (p q : Nat) : Bool :=
  let check (m n : Int) : Bool := decide (((forms m n).filter (fun a => a % (q : Int) == 0)).length ≤ 1)
  (List.range q).all (fun m => check m 1) &&
  (List.range (q/p)).all (fun n => check 1 (p*n))

theorem binary_cutoffs :
    [copaidCheck 2 4,copaidCheck 3 9,copaidCheck 5 25,copaidCheck 7 49,copaidCheck 11 11]
       = [true,true,true,true,true] := by decide

end RKResearch.Certified.DIRK12TwoCopyTangentCore
