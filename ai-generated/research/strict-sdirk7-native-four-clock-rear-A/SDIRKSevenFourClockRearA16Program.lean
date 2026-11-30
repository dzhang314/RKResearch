module
public import SDIRKSevenFourClockFinalGProgram
public import SDIRKSevenAALeaderProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open TowerVector

def rearA16Low : List Int :=
  [60025000,-480200000,1655403750,-3184326250,3634691375,-2261007000,251625325,
   798495250,-714050775,293727100,-53652155,-4427460,4652525,-1071250,121473,-6908]

section Tape
variable {A : Type u} [Arithmetic A]

def rearA16N (y : A) : A :=
  horner y [-18458920882044900288804500,529077350122306059233250,-6243608961336935786850,
    39021278362227728175,-137450291880046365,262881734742675,-219480981495,-7764435,72063,-17]

def rearA16D (y : A) : A :=
  horner y [25558505836677554246037000,-651172123227453611364000,6628742610197577140250,
    -34201604045071653750,93512214128441025,-129048547892400,80280930285,-28839330,7065]

/-- Integral homogenization of the actual rear arithmetic bank,
interpreting its literal gap at N/D without using division in the tape. -/
def rearA16Bank (n d : A) (i : Fin 3) : A :=
  if i=0 then numR 2*n⇈2*(n ⊖ d)
  else if i=1 then -(numR 2*n*(n ⊖ numR 2*d)*(numR 2*n ⊖ d))
  else (n ⊖ numR 2*d)*(n ⊖ d)⇈2

def rearA16Pairs (front : Bool) (y l u n d : A) : A×A :=
  let h := if front then ghostBank false u else simpleZBank
  let k := rearA16Bank n d
  let f := ghostAdvance h
  let g := ghostAdvance k
  let t := fourGScaledBeta y l h g 0
  let h₁ := fourGScaledBeta y l h g 1
  let k₁ := fourGScaledBeta y l f k 1
  (fourGScaledBeta y l f g 0,
    fourGScaledBeta y l h k 2*t⇈2 ⊖
      (h₁+k₁)*fourGScaledBeta y l h k 1*t+h₁*k₁*fourGScaledBeta y l h k 0)
end Tape

local instance : Arithmetic Int := coeffIntArith
abbrev RAZ := TowerVector.Vec Int 15

def rearA16Rel : RAZ := ⟨scaledSide 157 rearA16Low,by rw [scaledSide_length]; decide⟩
@[implicit_reducible] def rearA16Ops : Arithmetic RAZ := gOps (·==0) rearA16Rel
local instance : Arithmetic RAZ := rearA16Ops
def rearA16Zero (x : RAZ) : Bool := x.val.all (·==0)
def rearA16Root : RAZ := gRoot 14
def rearA16Load (s : String) : RAZ := ⟨(singularDecodeColumn s).take 16,List.length_take_le _ _⟩

def rearA16RawGap : RAZ := rearA16D rearA16Root

def rearA16FrontZ : RAZ :=
  let y := rearA16Root
  (rearA16Pairs false y (numR 157) (numR 0) (rearA16N y) (rearA16D y)).1

def rearA16FrontA : List RAZ × List RAZ :=
  letI : Arithmetic (List RAZ) := listArith RAZ
  let y := rearA16Root
  rearA16Pairs true [y] (numR 157) [numR 0,numR 1] [rearA16N y] [rearA16D y]

def rearA16FrontAConst : RAZ := fourGPseudoConst rearA16FrontA.1 rearA16FrontA.2

def rearA16FrontATails : Bool :=
  ((fourGPseudoA rearA16FrontA.1 rearA16FrontA.2).drop 3).all rearA16Zero &&
  ((fourGPseudoB rearA16FrontA.1 rearA16FrontA.2).drop 2).all rearA16Zero

def rearA16Pass (t weight : RAZ) (m : Int) : Bool :=
  rearA16Zero (weight*t ⊖ (m:RAZ))

end RKResearch.Certified.MixedResidue.AAFour
end
