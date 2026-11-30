module
public import SDIRKSevenAASpectral101Program
public import SDIRKSevenAASpectral101LargeData

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open TowerVector (fill)

def res101LargeEntry : Spectral101Entry := spectral101Entry16
abbrev Res101LargeV := Spectral101V res101LargeEntry

local instance : Arithmetic Nat := mod101Scalar
local instance : Arithmetic Res101LargeV := res101Ops res101LargeEntry

def decode101Row (row : String) (n : Nat) : List Nat :=
  let digits:=row.toList.toArray
  let atN:=fun j : Nat=>((digits[j]?).getD '0').toNat-48
  (List.range n).map (fun j=>100*atN (3*j)+10*atN (3*j+1)+atN (3*j+2))

def res101LargeData : List Res101LargeV := spectral101LargeRows.map (fun s=>res101Vec res101LargeEntry (decode101Row s 1012))

def res101Packed (i : Nat) : Res101LargeV := (res101LargeData[i]?).getD (numR 0)

def res101LargeCached : List Res101LargeV × Res101LargeV := (res101LargeData.take 10,res101Packed 10)

def res101LargeCacheCheck : Bool :=
  let ref:=powersWithNext (res101Z res101LargeEntry) (numR 1) 10
  ((ref.1.map fill)==(res101LargeCached.1.map fill)) &&
    (fill ref.2==fill res101LargeCached.2)

def res101LargePadEq (a b : Res101LargeV) : Bool := fill a==fill b

def res101LargeFRead : Res101LargeV :=
  blockedTape primaryFCoeffs 30 4 (res101S res101LargeEntry) (res101Z res101LargeEntry) res101LargeCached

def res101LargeBlock (off : Nat) : Res101LargeV :=
  groupHorner (fun j=>if j≤92 then horner (res101S res101LargeEntry) (jetColumn secondaryHCoeffs j) else numR 0)
    res101LargeCached.1 res101LargeCached.2 10 off 5

def res101LargeFront : Bool := res101Zero res101LargeEntry res101LargeFRead

def res101LargeRearLow : Bool := res101LargePadEq (res101LargeBlock 0) (res101Packed 11)
def res101LargeRearHigh : Bool := res101LargePadEq (res101LargeBlock 50) (res101Packed 12)
def res101LargeRearCombine : Bool := res101Zero res101LargeEntry
  (res101Packed 11+(res101LargeCached.2⇈5)*res101Packed 12)

def res101LargeUnits : Bool := res101UnitChecks (res101Group0++res101Group1) res101LargeEntry

def res101WidePassed : Bool := res101LargeCacheCheck && res101LargeFront && res101LargeRearLow &&
  res101LargeRearHigh && res101LargeRearCombine && res101LargeUnits

end RKResearch.Certified.MixedResidue.AAFour
end
