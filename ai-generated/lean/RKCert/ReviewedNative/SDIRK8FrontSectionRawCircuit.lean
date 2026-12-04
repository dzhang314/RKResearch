module

public import RKCert.ReviewedNative.SDIRK8EqualOpeningRawInput
public import RKCert.ReviewedNative.SDIRK8FrontSectionIntermediateData
public import RKCert.ReviewedNative.IntegerKroneckerTransfer

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Section3
open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker IntegerPolyRootReplay.DiagonalGrid
open KroneckerSource Legendre Legendre.Expressions
local infixl:65 " ⊞ " => Circuit.add
local infixl:65 " ⊟ " => Circuit.sub
local infixl:70 " ⊠ " => Circuit.mul

def variableC : Circuit:=.atom [0,1]

/-- Set the diagonal to three and identify the two openings, but preserve
the full fourth clock as a second, independent indeterminate. -/
def collapse : F→Circuit
  | .atom p=>intC (IntegerPolyRootReplay.eval p (3:ℤ))
  | .u|.v=>variableC
  | .add p q=>collapse p ⊞ collapse q
  | .sub p q=>collapse p ⊟ collapse q
  | .mul p q=>collapse p ⊠ collapse q

variable {R : Type*} [CommRing R]

theorem variable_value (u x : R) : Kronecker.value u x variableC=u := by
  simp [variableC,Kronecker.value,IntegerPolyRootReplay.eval]

theorem collapse_value (u x : R) (f : F) :
    Kronecker.value u x (collapse f)=DiagonalGrid.read (3:R) u u f := by
  induction f with
  | atom p=>
    have h:=Kronecker.map_horner (Int.castRingHom R) (3:ℤ) p
    simpa only [collapse,intC_value,DiagonalGrid.read,Int.coe_castRingHom,Int.cast_ofNat] using h
  | u|v=>exact variable_value u x
  | add a b h q=>exact congrArg₂ (fun a b:R=>a+b) h q
  | sub a b h q=>exact congrArg₂ (fun a b:R=>a-b) h q
  | mul a b h q=>exact congrArg₂ (fun a b:R=>a*b) h q

def primitiveBeta (u : Circuit) := intC 1 ⊞ intC 2 ⊠ u ⊟ powC u 2
def primN (u h : Circuit) := primitiveBeta u ⊠
  ((u ⊟ intC 2) ⊠ (intC 4 ⊠ powC u 2 ⊞ u ⊟ intC 2) ⊞
    intC 3 ⊠ (u ⊟ intC 1) ⊠ (powC u 2 ⊞ intC 3 ⊠ u ⊟ intC 2) ⊠ h ⊟
    intC 3 ⊠ u ⊠ (u ⊟ intC 2) ⊠ (intC 2 ⊠ u ⊟ intC 1) ⊠ powC h 2 ⊞
    (u ⊟ intC 2) ⊠ powC (u ⊟ intC 1) 2 ⊠ powC h 3)
def primV (u h : Circuit) := (u ⊟ intC 2) ⊠ primitiveBeta u ⊠ (intC 4 ⊠ powC u 2 ⊞ u ⊟ intC 2)
  ⊞ (powC u 5 ⊟ intC 6 ⊠ powC u 4 ⊞ intC 8 ⊠ powC u 3 ⊞ intC 8 ⊠ powC u 2 ⊟ intC 3 ⊠ u ⊟ intC 2) ⊠ h

def scalarC (g u e q₁ q₂ : Circuit) (p d : Fin 3→Circuit) (x : Circuit) :=
  let actual:=g ⊠ x
  let n:=primN u (x ⊟ intC 1);let v:=primV u (x ⊟ intC 1)
  let l:=intC 1 ⊟ intC 20 ⊠ actual ⊞ intC 90 ⊠ powC actual 2 ⊟ intC 140 ⊠ powC actual 3 ⊞ intC 70 ⊠ powC actual 4
  let P:=p 0 ⊞ p 1 ⊠ actual ⊞ p 2 ⊠ powC actual 2;let D:=d 0 ⊞ d 1 ⊠ actual ⊞ d 2 ⊠ powC actual 2
  q₁ ⊠ (e ⊠ l ⊠ powC v 2 ⊟ n ⊠ v ⊠ P) ⊞ q₂ ⊠ n ⊠ (D ⊠ v ⊟ e ⊠ n)

theorem scalar_value2 (a h : R) (g u e q₁ q₂ : Circuit) (p d : Fin 3→Circuit) (x : Circuit) :
    value a h (scalarC g u e q₁ q₂ p d x)=FullFourth.sector (value a h g) (value a h u) (value a h e)
      (value a h q₁) (value a h q₂) (fun i=>value a h (p i)) (fun i=>value a h (d i)) (value a h x) := by
  simp only [scalarC,primN,primV,primitiveBeta,FullFourth.sector,Donor.Primitive.num,Donor.Primitive.den,
    Donor.Primitive.B,value,intC_value,powC_value,Int.cast_one,Int.cast_ofNat]

def rawC := scalarC (intC 3) variableC (collapse (massF diagonal .u)) (collapse FullFourth.qF₁)
  (collapse FullFourth.qF₂) (fun i=>collapse (pF false diagonal .u i)) (fun i=>collapse (dF false diagonal .u i)) .y

theorem raw_read (u : R) : value (Polynomial.C u) Polynomial.X rawC=FullFourth.raw (3:R) u u := by
  simp only [rawC,scalar_value2,intC_value,Int.cast_ofNat,variable_value,value,collapse_value,FullFourth.raw,
    FullFourth.read_map (Polynomial.C : R→+*Polynomial R) (3:R) u u,map_ofNat]

def rawList : List ZP:=[k0,k1,k2,k3,k4,k5,k6]
def candidate := nestedC .y (rawList.map Circuit.atom)

end RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Section3
