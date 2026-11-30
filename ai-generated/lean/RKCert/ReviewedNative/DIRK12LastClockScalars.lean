module

public import Init

@[expose] public section

namespace RKCert.ReviewedNative.DIRK12LastClockScalars

set_option maxHeartbeats 0
set_option maxRecDepth 10000

private def det : Nat → List (List Rat) → Rat
  | 0, _ => 1
  | _ + 1, [] => 0
  | n + 1, row :: rows =>
    (row.zipIdx).foldl (fun s (x, i) =>
      let a := det n (rows.map (fun r => r.take i ++ r.drop (i+1)))
      if i % 2 = 0 then s + x*a else s - x*a) 0

private def xy (j : Nat) : Rat := 1 / ((j+2 : Nat) : Rat) / ((j+3 : Nat) : Rat)

private def jacobi : List Rat := [-1/132, 5/33, -10/11, 25/11, -5/2, 1]

private def pair (j : Nat) : Rat :=
  (jacobi.zipIdx).foldl (fun s (c, i) => s + c * xy (i+j)) 0

theorem jacobiWeightedOrthogonality : ∀ j : Fin 5, pair j.val = 0 := by decide +kernel

theorem jacobiWeightedHankelDeterminant :
    det 5 ((List.range 5).map (fun i => (List.range 5).map (fun j => xy (i+j)))) =
      1/31052236723200000 := by decide +kernel

theorem denominatorPrimeSupport : 31052236723200000 =
    2^13 * 3^8 * 5^5 * 7^5 * 11 := by decide +kernel

#print axioms jacobiWeightedOrthogonality
#print axioms jacobiWeightedHankelDeterminant
#print axioms denominatorPrimeSupport

end RKCert.ReviewedNative.DIRK12LastClockScalars
