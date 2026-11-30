module
public import SDIRKSevenThirdSpectralData
public import SDIRKSevenThirdResidueData
public import SDIRKSevenNormalizedVector

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open TowerVector

@[implicit_reducible] def mod149Scalar : Arithmetic Nat := residueOps 149
local instance : Arithmetic Nat := mod149Scalar

def thirdHInt (i : Fin 4) : Int :=
  match i.val with
  | 0=>2 | 1=>3 | 2=>-12 | _=>4

def thirdHNat (i : Fin 4) : Nat := fromInt 149 (thirdHInt i)
def thirdHInv : Nat := 112

abbrev ThirdUV := TowerVector.Vec Nat 2
@[implicit_reducible]
def thirdUOps : Arithmetic ThirdUV :=
  gOps (·==0) (normalizedVec thirdHNat thirdHInv)

def thirdUZero (x : ThirdUV) : Bool := x.val.all (·==0)
def thirdURootV : ThirdUV := gRoot 1

def thirdFRow (i : Nat) : List Int := thirdFTerms.map (fun r=>(r[i]?).getD 0)

def thirdUVOf (r : List Nat) : ThirdUV :=
  ⟨r.take 3,by have h := List.length_take_le 3 r; exact h⟩

def thirdFInvV : ThirdUV := thirdUVOf thirdUInvData

def thirdFColV (i : Fin 31) : ThirdUV :=
  letI : Arithmetic ThirdUV := thirdUOps
  horner thirdURootV (thirdFRow i.val)

abbrev ThirdZV := TowerVector.Vec ThirdUV 29
@[implicit_reducible]
def thirdZOps : Arithmetic ThirdZV :=
  letI : Arithmetic ThirdUV := thirdUOps
  gOps thirdUZero (normalizedVec thirdFColV thirdFInvV)

def thirdZRootV : ThirdZV :=
  letI : Arithmetic ThirdUV := thirdUOps
  gRoot 28

def thirdZU0 : ThirdZV := gConst thirdURootV

def thirdGValue (table : Fin 4→BivCoeff) : ThirdZV :=
  letI : Arithmetic ThirdZV := thirdZOps
  primaryDet (fun i=>bihorner thirdZRootV thirdZU0 (thirdQTerms i))
    (fun i=>bihorner thirdZRootV thirdZU0 (table i))

def thirdZOF (rows : List (List Nat)) : ThirdZV :=
  ⟨(rows.take 30).map thirdUVOf,by rw [List.length_map]; exact List.length_take_le 30 rows⟩

def thirdZPad (p : ThirdZV) : List (List Nat) :=
  letI : Arithmetic ThirdUV := thirdUOps
  (fill p).map fill

def thirdFLeadPassed : Bool :=
  letI : Arithmetic ThirdUV := thirdUOps
  fill (thirdFInvV*thirdFColV (Fin.last 30))==fill ((numR 1):ThirdUV)

def thirdGUnitPassed (table : Fin 4→BivCoeff) (inv : List (List Nat)) : Bool :=
  letI : Arithmetic ThirdZV := thirdZOps
  thirdZPad (thirdGValue table * thirdZOF inv)==thirdZPad ((numR 1):ThirdZV)

def thirdResiduePassed : Bool := thirdFLeadPassed &&
  (thirdGUnitPassed thirdRank2Terms thirdRankInvData &&
   thirdGUnitPassed thirdCubicTerms thirdDoubleInvData)

end RKResearch.Certified.MixedResidue.AAFour
end
