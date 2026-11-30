module
public import SDIRKSevenCausalPseudoProgram
public import SDIRKSevenSimpleGhostProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

local instance : Arithmetic Int := coeffIntArith
local instance : Arithmetic GhostV := ghostVArith
local instance (A : Type u) [Arithmetic A] : Arithmetic (List A) := listArith A

abbrev SingularZ := List GhostV
abbrev SingularV := List SingularZ

def singularLinearTapes (front : Bool) : SingularV×SingularV :=
  let z : SingularV := [[numR 0,numR 1]]
  let u : SingularV := [[ghostVRoot]]
  let v : SingularV := [[],[numR 1]]
  let H := if front then ghostBank false u else simpleZBank
  let K := ghostBank false v
  (ghostPairTapeQ z H K,ghostPairTapeP z H K)

def singularLinearRaw (front : Bool) : SingularV :=
  let (q,p) := singularLinearTapes front
  causalFixedPseudoRemainder q (causalFixedPseudoRemainder p q 9 3) 3 2

def singularLinearConst (front : Bool) : SingularZ := (singularLinearRaw front)[0]?.getD []
def singularLinearLead (front : Bool) : SingularZ := (singularLinearRaw front)[1]?.getD []
def singularLinearTailCheck (front : Bool) : Bool := ((singularLinearRaw front).drop 2).all (·.all ghostVZero)

end RKResearch.Certified.MixedResidue.AAFour
end
