module

public import Init

@[expose] public section

namespace RKResearch.DIRK13FrozenFive

def scale : Nat := 360360
def coeffs : List Int := [-720, 12600, -67200, 151200, -151200, 55440]
/-- The coefficient list is that of 55440 π; the extra power is the weight X. -/
def scaledMoment (k : Nat) : Int :=
  (coeffs.zipIdx.map fun (a,i) => a * Int.ofNat (scale / (i+k+2))).foldl (· + ·) 0

theorem denominators :
    ([2,3,4,5,6,7,8,9,10,11,12,13].map (fun n => scale % n)) =
    List.replicate 12 0 := by decide

theorem orthogonalMoments :
    ([0,1,2,3,4].map scaledMoment) = List.replicate 5 0 := by decide

theorem nextMoments :
    scaledMoment 5 * 2561328 = Int.ofNat (55440*scale) ∧
    scaledMoment 6 * 792792 = Int.ofNat (55440*scale) ∧
    13 * scaledMoment 6 = 42 * scaledMoment 5 := by decide

#print axioms denominators
#print axioms orthogonalMoments
#print axioms nextMoments
end RKResearch.DIRK13FrozenFive
