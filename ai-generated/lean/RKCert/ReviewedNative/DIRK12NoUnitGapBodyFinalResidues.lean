module

public import Init

/-! Final three scalar body residue shapes: no nonzero scale leaves
both exact weighted nodal moments in characteristic 29. -/

@[expose] public section
namespace RKResearch.Certified.DIRK12NoUnitGapBodyFinalResidues

set_option maxRecDepth 15000
set_option maxHeartbeats 0

def p : Nat := 29
def polynomial (nodes : List Nat) : List Nat :=
  nodes.foldl (fun f q => List.zipWith (fun a b => (a+(p-q)*b)%p)
                                    (0::f) (f++[0])) [1]
def bilinearMoment (f : List Nat) (k : Nat) : Nat :=
  f.zipIdx.foldl (fun u (a,j) =>
     let n:=j+k
     let inv:=(((n+2)*(n+3)*(n+4)*(n+5))%p)^27%p
     (u+a*6*inv)%p) 0
def noScale (ratios : List Nat) : Bool :=
  (List.range 28).all fun a =>
    let z:=a+1
    let f:=polynomial (z :: ratios.map (fun c => z*c%p))
    bilinearMoment f 0 != 0 || bilinearMoment f 1 != 0

theorem first_final_shape : noScale [15,20,21,23,27] = true := by decide
theorem second_final_shape : noScale [3,9,12,26,28] = true := by decide
theorem third_final_shape : noScale [2,15,23,26,27] = true := by decide

end RKResearch.Certified.DIRK12NoUnitGapBodyFinalResidues
