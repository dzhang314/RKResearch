module

public import SDIRKSevenAASecondaryHData

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

section Program
variable {R : Type u} [Arithmetic R]

def pH (z s : R) : R := bihorner z s secondaryHCoeffs

def pTriValue (t : Trio R) (w : R) : R :=
  t.r0+t.r1*w+t.r2*(w ⇈ 2)

def pStep (p : Fin 4→R) (t : Trio R) (c β : R) : Trio R :=
  ⟨β*c ⊖ t.r2*p 0,p 3*t.r0 ⊖ t.r2*p 1,p 3*t.r1 ⊖ t.r2*p 2⟩

def pReduce (p : Fin 4→R) (t : Trio R) (α : R) : List R → Trio R
  | [] => t
  | c::cs =>
    let β := α*p 3
    pReduce p (pStep p t c β) β cs

def dTop (z s : R) : Trio R :=
  ⟨bihorner z s secondaryDCoeffs[9]!,bihorner z s secondaryDCoeffs[10]!,
    bihorner z s secondaryDCoeffs[11]!⟩

def dLow (z s : R) : List R :=
  ((secondaryDCoeffs.take 9).map (bihorner z s)).reverse

def pPseudo (z s : R) : Trio R :=
  pReduce (qValues s z) (dTop z s) (numR 1) (dLow z s)

def pTripleCoeffs (t : Trio R) (i : Fin 4) : R :=
  match i.val with
  | 0 => t.r0
  | 1 => t.r1
  | 2 => t.r2
  | _ => numR 0

def pHDet (z s : R) : R := primaryDet (qValues s z) (pTripleCoeffs (pPseudo z s))

end Program

def secondaryZ : BivCoeff := [[0,1]]
def secondaryS : BivCoeff := [[],[1]]

def secondaryHDifference : BivCoeff :=
  letI : Arithmetic BivCoeff := bivArith
  let z := secondaryZ
  let s := secondaryS
  pHDet z s+numR 1024*(qValues s z 3 ⇈ 19)*pH z s

def secondaryHPassed : Bool :=
  secondaryHDifference.all (fun a=>a.all (fun c=>c==0))

end RKResearch.Certified.MixedResidue.AAFour
end
