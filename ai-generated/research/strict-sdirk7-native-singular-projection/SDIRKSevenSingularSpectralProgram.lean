module
public import SDIRKSevenSingularLinearProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

/-- Large digits stay as decimal strings for the parser; the exact
arithmetic receipt evaluates every decoded coefficient. -/
def singularDecodeColumn (s : String) : List Int :=
  if s.isEmpty then [] else (s.splitOn ",").map (fun c=>c.toInt?.getD 0)

def singularDecodePower (s : String) : List (List Int) :=
  if s.isEmpty then [] else (s.splitOn ";").map singularDecodeColumn

structure SingularProjectionCertificate where
  norm : Int
  degree30 : List (List Int)
  stride2 : List (List Int)
  stride1 : List (List Int)
  stride0 : List (List Int)
  qWeight : List (List (List Int))
  pWeight : List (List (List Int))

structure SingularQuarticRead where
  readScale : Int
  readQuot : List (List Int)
  unitNorm : Int
  unitFactorWeight : List (List Int)
  unitLeadWeight : List (List Int)

structure SingularGapCertificate where
  const : List (List Int)
  lead : List (List Int)
  reads : Fin 3→SingularQuarticRead

section Expressions
variable {A : Type u} [Arithmetic A]

def singularProjectionDiff (z Q P f f₂ f₁ f₀ a b : A) (n : Int) : A :=
  a*Q+b*P ⊖ (n:A)*(z⇈24)*f₂*(f₁⇈2)*(f₀⇈3)*f

def singularGapDiff (z raw a : A) : A := raw ⊖ (z⇈14)*a

def singularQuarticReadDiff (f a b q : A) (stride : Nat) (n : Int) : A :=
  (n:A)*(a+numR stride*b) ⊖ f*q

def singularQuarticUnitDiff (f b q p : A) (n : Int) : A := q*f+p*b ⊖ (n:A)
end Expressions

local instance : Arithmetic Int := coeffIntArith
local instance : Arithmetic GhostV := ghostVArith
local instance (A : Type u) [Arithmetic A] : Arithmetic (List A) := listArith A

def singularZLoad (a : List (List Int)) : SingularZ := a.map ghostVLoad

def singularProjectionDifference (front : Bool) (t : SingularProjectionCertificate) : SingularV :=
  let z : SingularV := [[numR 0,numR 1]]
  let (Q,P) := singularLinearTapes front
  singularProjectionDiff z Q P [singularZLoad t.degree30]
    [singularZLoad t.stride2] [singularZLoad t.stride1] [singularZLoad t.stride0]
    (t.qWeight.map singularZLoad) (t.pWeight.map singularZLoad) t.norm

def singularProjectionPassed (front : Bool) (t : SingularProjectionCertificate) : Bool :=
  (singularProjectionDifference front t).all (·.all ghostVZero)

def singularGapScalePassed (front : Bool) (t : SingularGapCertificate) : Bool :=
  let z : SingularZ := [numR 0,numR 1]
  (singularGapDiff z (singularLinearConst front) (singularZLoad t.const)).all ghostVZero &&
  (singularGapDiff z (singularLinearLead front) (singularZLoad t.lead)).all ghostVZero

def singularQuarticPassed (q : List (List Int)) (s : SingularGapCertificate)
    (g : SingularQuarticRead) (stride : Nat) : Bool :=
  let f := singularZLoad q
  let a := singularZLoad s.const
  let b := singularZLoad s.lead
  (singularQuarticReadDiff f a b (singularZLoad g.readQuot) stride g.readScale).all ghostVZero &&
  (singularQuarticUnitDiff f b (singularZLoad g.unitFactorWeight) (singularZLoad g.unitLeadWeight)
    g.unitNorm).all ghostVZero

end RKResearch.Certified.MixedResidue.AAFour
end
