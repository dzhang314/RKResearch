module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.FullElevenDispatch

def gainCases : List (Nat × Nat × Nat × Nat) :=
  (List.range 5).flatMap fun a =>
    (List.range 5).flatMap fun b =>
      (List.range 5).flatMap fun c =>
        ((List.range 5).filter fun d =>
          0<a && 0<b && 0<c && 0<d && a+b+c+d=5).map
          (fun d => (a,b,c,d))

def numericalRanks : List (List Nat) :=
  gainCases.map fun (a,b,c,d) => [14,14+a,14+a+b,14+a+b+c,14+a+b+c+d]

def reverseRanks : List (List Nat) :=
  gainCases.map fun (a,b,c,_) =>
    [19-(14+a+b+c),19-(14+a+b),19-(14+a),19-14,19-12-1]

theorem allFour :
    numericalRanks =
      [[14,15,16,17,19],[14,15,16,18,19],[14,15,17,18,19],[14,16,17,18,19]] ∧
    reverseRanks =
      [[2,3,4,5,6],[1,3,4,5,6],[1,2,4,5,6],[1,2,3,5,6]] := by decide

theorem primalNumericBand (j z : Nat) (hj : 8 ≤ j) (hz : z ≤ 2) :
    8+z+(j-2-z+1)=j+7 := by omega

theorem dualNumericBand (j k : Nat) (hj : 8 ≤ j) (hk : k ≤ 2)
    (hcap : j ≤ 12-k) :
    19-k-(12-k-j)=j+7 := by omega

theorem finalNumericClosure (k : Nat) (hk : k ≤ 2) :
    (19:Nat)-k=12-k+7 := by omega

end RKResearch.DIRK14.FullElevenDispatch

#print axioms RKResearch.DIRK14.FullElevenDispatch.allFour
#print axioms RKResearch.DIRK14.FullElevenDispatch.dualNumericBand
