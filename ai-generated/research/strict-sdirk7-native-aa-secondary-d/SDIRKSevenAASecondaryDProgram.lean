module

public import SDIRKSevenAASecondaryDData

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

section Program
variable {R : Type u} [Arithmetic R]

def trihorner (z s w : R) (p : List (List (List Int))) : R :=
  p.foldr (fun r t=>bihorner z s r+w*t) (numR 0)

def pDSym (z s w : R) : R := trihorner z s w secondaryDCoeffs

def pKap (t : R) : R := numR 1+numR 2*t ⊖ (t ⇈ 2)

def pNormalD (t : R) : R := -numR 2+t+numR 4*(t ⇈ 2) ⊖ (t ⇈ 3)

def pDGuard (u v : R) : R :=
  (u ⇈ 3)*(v ⇈ 3)*pKap u*pKap v*pNormalD u*pNormalD v

end Program

abbrev TrivCoeff := List BivCoeff

@[implicit_reducible]
def trivArith : Arithmetic TrivCoeff := @listArith BivCoeff bivArith

def trivZ : TrivCoeff := [[[0,1]]]
def trivV : TrivCoeff := [[[],[1]]]
def trivU : TrivCoeff := [[],[[1]]]

def secondaryDifference : TrivCoeff :=
  letI : Arithmetic TrivCoeff := trivArith
  let u := trivU
  let v := trivV
  let z := trivZ
  pRaw z u v ⊖ numR 32*pDGuard u v*pDSym z (u+v) (u*v)

def secondaryCoeffPassed : Bool :=
  secondaryDifference.all (fun p=>p.all (fun row=>row.all (fun c=>c==0)))

end RKResearch.Certified.MixedResidue.AAFour
end
