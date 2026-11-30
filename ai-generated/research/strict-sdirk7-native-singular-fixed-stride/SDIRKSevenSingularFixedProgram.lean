module
public import SDIRKSevenSimpleGhostProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

section Tape
variable {A : Type u} [Arithmetic A]

def fixedNodalCoeffs (marks : List A) : List A :=
  marks.foldr (fun x r=>coeffProduct [-x,numR 1] r) [numR 1]

def fixedMeanSix (z : A) (marks : List A) : A :=
  let p := fixedNodalCoeffs marks
  ghostSum (List.ofFn (fun i : Fin 7=>
    p[i.val]?.getD (numR 0)*(z⇈i.val)*numR (420/(i.val+1))))

def fixedSingularTapes (front two : Bool) (z u : A) : A×A×A×A :=
  let v : A := numR (if two then 2 else 1)
  let h := if front then ghostBank false u else simpleZBank
  let k := ghostBank false v
  let t := ghostBeta z h (ghostAdvance k) 0
  let l := ghostBeta z h (ghostAdvance k) 1
  let m := ghostBeta z (ghostAdvance h) k 1
  let h₁ := t*(numR 1+u)
  let h₂ := t*(if front then numR 1+numR 2*u else numR 3 ⊖ u)
  let tail₀ := t*(z ⊖ numR 1 ⊖ numR 2*v)
  let tail₁ := t*(z ⊖ numR 1 ⊖ v)
  let tail₂ := t*(z ⊖ numR 1)
  let rep := z*m ⊖ (if two then tail₂ else tail₁)
  let mean := fixedMeanSix (z*t) [h₁,h₂,z*l,tail₀,tail₁,tail₂]
  (ghostPairTapeQ z h k,ghostPairTapeP z h k,rep,mean)

def fixedSingularDiff (front two : Bool) (z u f q p r h m : A)
    (nq nr nm : Int) : A×A×A :=
  let (Q,P,R,I) := fixedSingularTapes front two z u
  (q*Q+p*P ⊖ (nq:A)*(if two then numR 1 else z)*f,
   (nr:A)*R ⊖ r*f,
   h*f+m*I ⊖ (nm:A))
end Tape

local instance : Arithmetic Int := coeffIntArith
local instance : Arithmetic GhostV := ghostVArith

/-- All arrays contain exact integers in the basis [1,u]. -/
structure FixedSingularCertificate where
  quartic : List (List Int)
  contactScale : Int
  qWeight : List (List Int)
  pWeight : List (List Int)
  repeatScale : Int
  repeatQuot : List (List Int)
  meanScale : Int
  quarticWeight : List (List Int)
  meanWeight : List (List Int)

def fixedSingularDifference (front two : Bool) (p : FixedSingularCertificate) :
    List GhostV×List GhostV×List GhostV :=
  letI : Arithmetic (List GhostV) := listArith GhostV
  let z : List GhostV := [numR 0,numR 1]
  let u : List GhostV := [ghostVRoot]
  fixedSingularDiff front two z u (p.quartic.map ghostVLoad) (p.qWeight.map ghostVLoad)
    (p.pWeight.map ghostVLoad) (p.repeatQuot.map ghostVLoad) (p.quarticWeight.map ghostVLoad)
    (p.meanWeight.map ghostVLoad) p.contactScale p.repeatScale p.meanScale

def fixedSingularPass (front two : Bool) (p : FixedSingularCertificate) : Bool :=
  let (a,b,c) := fixedSingularDifference front two p
  a.all ghostVZero && b.all ghostVZero && c.all ghostVZero

end RKResearch.Certified.MixedResidue.AAFour
end
