module

public import SDIRKSevenAAPrimaryCoeffData
public import SDIRKSevenAAFourFiniteProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

/-- Polynomial coefficient lists in ascending powers, with no trimming
or finite-field assumption. Trailing zero coefficients are harmless. -/
def coeffProduct {A : Type u} [Arithmetic A] (p q : List A) : List A :=
  p.foldr (fun a t=>addCoeffs (q.map (fun b=>a*b)) (numR 0::t)) []

@[implicit_reducible]
def listArith (A : Type u) [Arithmetic A] : Arithmetic (List A) where
  intCast := fun n=>[(n:A)]
  add := addCoeffs
  mul := coeffProduct
  neg := List.map (fun a=> -a)
  inv := fun _=>[]

@[implicit_reducible]
def coeffIntArith : Arithmetic Int where
  intCast := fun n=>n
  add := Int.add
  mul := Int.mul
  neg := Int.neg
  inv := fun _=>0

abbrev BivCoeff := List (List Int)

@[implicit_reducible]
def bivArith : Arithmetic BivCoeff :=
  @listArith (List Int) (@listArith Int coeffIntArith)

/-- The small Bézout determinant in the five-operation arithmetic
interface. The formula itself uses no inverses. -/
def primaryDet {A : Type u} [Arithmetic A] (p q : Fin 4→A) : A :=
  let w := wEdge p q
  let a := w 1 0
  let b := w 2 0
  let c := w 3 0
  let d := c + w 2 1
  let e := w 3 1
  let f := w 3 2
  a*(d*f ⊖ e*e) ⊖ b*(b*f ⊖ e*c)+c*(b*e ⊖ d*c)

def primaryZ4 : BivCoeff := [[0,0,0,0,1]]

def primaryDifference : BivCoeff :=
  letI : Arithmetic BivCoeff := bivArith
  primaryDet qCoeffs bareCoeffs ⊖ numR 48 * primaryZ4 * primaryFCoeffs

/-- Checks every exact integer coefficient, not evaluations or residues. -/
def primaryCoeffPassed : Bool :=
  primaryDifference.all (fun row=>row.all (fun c=>c==0))

end RKResearch.Certified.MixedResidue.AAFour
end
