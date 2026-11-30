module

public import Init

@[expose] public section

namespace RKResearch.DIRK13MovingPrefix

def scale : Nat := 360360

-- All denominators in the six displayed tests divide scale.
def scaledMoment (k : Nat) (coeffs : List Int) : Int :=
  (coeffs.zipIdx.map fun (a,i) =>
    a * (Int.ofNat (scale / (k+i+2)) - Int.ofNat (scale / (k+i+3)))).foldl (· + ·) 0

def J₄ : List Int := [1, -14, 56, -84, 42]
def J₅ : List Int := [-1, 20, -120, 300, -330, 132]

theorem denominators :
    ([2,3,4,5,6,7,8,9,10,11,12,13].map (fun n => scale % n)) =
    List.replicate 12 0 := by decide

theorem lowMoments :
    ([0,1,2,3].map fun k => (scaledMoment k J₄, scaledMoment k J₅)) =
    List.replicate 4 (0,0) := by decide

theorem topMoments :
    scaledMoment 4 J₄ * 582120 = Int.ofNat (42*scale) ∧
    scaledMoment 4 J₅ = 0 ∧
    scaledMoment 5 J₄ * 232848 = Int.ofNat (42*scale) ∧
    scaledMoment 5 J₅ * 9513504 = Int.ofNat (132*scale) := by decide

theorem clockSumFactors :
    2 * scaledMoment 5 J₄ = 5 * scaledMoment 4 J₄ ∧
    26 * 22 * 42 * scaledMoment 5 J₅ =
      5 * 7 * 132 * scaledMoment 4 J₄ := by decide

#print axioms denominators
#print axioms lowMoments
#print axioms topMoments
#print axioms clockSumFactors

end RKResearch.DIRK13MovingPrefix
