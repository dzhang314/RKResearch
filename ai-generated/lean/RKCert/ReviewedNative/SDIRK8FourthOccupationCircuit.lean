module

public import RKCert.ReviewedNative.SDIRK8FourthOccupationPhysical
public import RKCert.ReviewedNative.SDIRK8ClockKroneckerTensor
public import RKCert.ReviewedNative.IntegerPolyPacking

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker
open RegularClock KroneckerSource DepthEight.MarkedCell SmallProjectiveCubicCut

local infixl:65 " ⊞ " => Circuit.add
local infixl:65 " ⊟ " => Circuit.sub
local infixl:70 " ⊠ " => Circuit.mul

def sharedCellC (p : Cell) :=
  panelC .y (fun j=>panelC .y (fun i=>.atom (p j i)))

def sharedBlockC (m : Fin 3→Fin 3→Cell) : NineCells Circuit := fun i j=>
  if i=1 then sharedCellC (m 2 j) ⊟ sharedCellC (m 1 j) else sharedCellC (m i j)

section Ring
variable {R : Type*} [CommRing R]

theorem sharedCellC_value (g u : R) (p : Cell) :
    Kronecker.value g u (sharedCellC p)=DepthEight.MarkedCell.value p g u u := by
  simp only [sharedCellC,panelC,Kronecker.value,DepthEight.MarkedCell.value,panel]

theorem sharedBlockC_value (g u : R) (m : Fin 3→Fin 3→Cell) :
    (fun i j=>Kronecker.value g u (sharedBlockC m i j))=intCells m g u u := by
  funext i j
  by_cases h : i=1 <;>
    simp only [sharedBlockC,intCells,reflected,h,ite_true,ite_false,Kronecker.value,sharedCellC_value]
end Ring

def strictC := fourC (minorC (sharedBlockC cellsStrict))
def mixedC := fourC (polarC (sharedBlockC cellsMass) (sharedBlockC cellsStrict))

def wedgeC (D x : Circuit) (r t : Bi Circuit) : Circuit :=
  (r.zz ⊠ t.zx ⊟ t.zz ⊠ r.zx) ⊞
  (D ⊠ (r.xz ⊠ t.zx ⊞ r.zz ⊠ t.xx ⊟ t.xz ⊠ r.zx ⊟ t.zz ⊠ r.xx)) ⊠ x ⊞
  (powC D 2 ⊠ (r.xz ⊠ t.xx ⊟ t.xz ⊠ r.xx)) ⊠ powC x 2

def orient {R : Type*} : Bool → Bi R → Bi R
  | false,r => r
  | true,r => reverseClockBi r

/-- Keep each orientation explicit so the arithmetic is not trusted
to supply a symmetry of the two raw clock rows. -/
def clockC (rev : Bool) (j : Fin 3) : Circuit :=
  wedgeC (.atom [0,1]) (intC 1 ⊞ intC (j.val:ℤ) ⊠ .y) (orient rev strictC) (orient rev mixedC)

section Ring
variable {R : Type*} [CommRing R]

theorem strictC_value (g u : R) :
    biValue g u strictC=integralRows g u u 0 := by
  change biValue g u (fourC (minorC (sharedBlockC cellsStrict)))=
    strictForm (intCells cellsStrict g u u)
  rw [four_minor,sharedBlockC_value]

theorem mixedC_value (g u : R) :
    biValue g u mixedC=integralRows g u u 1 := by
  change biValue g u (fourC (polarC (sharedBlockC cellsMass) (sharedBlockC cellsStrict)))=
    mixedForm (intCells cellsMass g u u) (intCells cellsStrict g u u)
  rw [four_polar,sharedBlockC_value,sharedBlockC_value]

theorem orient_biValue (rev : Bool) (g u : R) (r : Bi Circuit) :
    biValue g u (orient rev r)=orient rev (biValue g u r) := by
  cases rev <;> rfl

theorem wedgeC_value (g u : R) (D x : Circuit) (r t : Bi Circuit) :
    Kronecker.value g u (wedgeC D x r t)=
      FrontClock.constant (biValue g u r) (biValue g u t)+
        FrontClock.linear (Kronecker.value g u D) (biValue g u r) (biValue g u t)*
          Kronecker.value g u x+
        FrontClock.square (Kronecker.value g u D) (biValue g u r) (biValue g u t)*
          (Kronecker.value g u x)^2 := by
  simp only [wedgeC,Kronecker.value,powC_value,FrontClock.constant,FrontClock.linear,FrontClock.square,biValue]

theorem clockC_value (rev : Bool) (j : Fin 3) (g u : R) :
    Kronecker.value g u (clockC rev j)=rawFourthClockRow rev g u u (1+(j.val:R)*u) := by
  have D : Kronecker.value g u (.atom [0,1])=g := by
    simp [Kronecker.value,IntegerPolyRootReplay.eval]
  have x : Kronecker.value g u (intC 1 ⊞ intC (j.val:ℤ) ⊠ .y)=1+(j.val:R)*u := by
    simp only [Kronecker.value,intC_value,Int.cast_one,Int.cast_natCast]
  simp only [clockC,wedgeC_value,D,x,orient_biValue,strictC_value,mixedC_value]
  cases rev <;> rfl

end Ring

/-- Specialize the second variable of the literal circuit while
preserving its first variable as a univariate integer circuit. -/
def specialize (z : ℤ) : Circuit→Packing.Expr
  | .atom f => .atom f
  | .y => .atom [z]
  | .add f h => .plus (specialize z f) (specialize z h)
  | .sub f h => .minus (specialize z f) (specialize z h)
  | .mul f h => .times (specialize z f) (specialize z h)

theorem specialize_value {R : Type*} [CommRing R] (z : ℤ) (g : R) (f : Circuit) :
    Packing.read g (specialize z f)=Kronecker.value g (z:R) f := by
  induction f with
  | atom a => rfl
  | y => simp only [specialize,Kronecker.value,Packing.read,IntegerPolyRootReplay.eval,mul_zero,add_zero]
  | add a b h i => exact congrArg₂ (fun a b:R=>a+b) h i
  | sub a b h i => exact congrArg₂ (fun a b:R=>a-b) h i
  | mul a b h i => exact congrArg₂ (fun a b:R=>a*b) h i

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied
