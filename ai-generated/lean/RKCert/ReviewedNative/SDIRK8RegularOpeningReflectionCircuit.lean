module

public import RKCert.ReviewedNative.SDIRK8FourthOccupationCircuit
public import RKCert.ReviewedNative.SDIRK8Split337SaturationData
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening

open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker
open RegularClock KroneckerSource RegularClock.FrontClock.Split337
open DepthEight.MarkedCell SmallProjectiveCubicCut Primitive.Occupied

local infixl:65 " ⊟ " => Circuit.sub
local infixl:70 " ⊠ " => Circuit.mul

def guard {R : Type*} [CommRing R] (g u : R) : R := g^2*u^3*(u-1)^2*(u-2)

def guardDiagonalC : Circuit := .atom [0,1]

def guardC : Circuit :=
  powC guardDiagonalC 2 ⊠ powC .y 3 ⊠
    powC (.y ⊟ intC 1) 2 ⊠ (.y ⊟ intC 2)

theorem guardC_read {R : Type*} [CommRing R] (g u : R) :
    Kronecker.value g u guardC=guard g u := by
  have gval : Kronecker.value g u guardDiagonalC=g := by
    simp [guardDiagonalC,Kronecker.value,IntegerPolyRootReplay.eval]
  simp only [guardC,guard,Kronecker.value,powC_value,intC_value,gval,Int.cast_one,Int.cast_ofNat]

def markedC := fourC (polarC (sharedBlockC cellsClock) (sharedBlockC cellsStrict))

theorem markedC_value {R : Type*} [CommRing R] (g u : R) :
    biValue g u markedC=integralRows g u u 2 := by
  change biValue g u (fourC (polarC (sharedBlockC cellsClock) (sharedBlockC cellsStrict)))=
    mixedForm (intCells cellsClock g u u) (intCells cellsStrict g u u)
  rw [four_polar,sharedBlockC_value,sharedBlockC_value]

def antiFactorC : Circuit := intC (-112) ⊠ guardC ⊠ tensorCircuit carrierData

def antiCoeff (i : Fin 4) : Circuit :=
  ![intC 2⊠markedC.zz⊟mixedC.zz, intC 2⊠markedC.xz⊟mixedC.xz,
    intC 2⊠markedC.zx⊟mixedC.zx, intC 2⊠markedC.xx⊟mixedC.xx] i

def antiExpected (i : Fin 4) : Circuit :=
  ![intC 0, antiFactorC, intC (-1) ⊠ antiFactorC, intC 0] i

set_option maxRecDepth 4096 in
theorem anti_integer_check (i : Fin 4) :
    Kronecker.check 24 (2^80) (antiCoeff i) (antiExpected i)=true := by
  fin_cases i <;> decide

theorem anti_factor_read {R : Type*} [CommRing R] (g u : R) :
    Kronecker.value g u antiFactorC=((-112:R)*guard g u)*carrier g u := by
  simp only [antiFactorC,Kronecker.value,guardC_read,tensorCircuit_read,intC_value,
    Int.cast_neg,Int.cast_ofNat,carrier]

/-- The original marked row differs from half the mass row by an
alternating bilinear form. No division by two is used. -/
theorem anti_row {R : Type*} [CommRing R] [Nontrivial R] (g u a d : R) :
    2*(integralRows g u u 2).eval ⟨a,1⟩ ⟨d,1⟩ -
      (integralRows g u u 1).eval ⟨a,1⟩ ⟨d,1⟩=
        (((-112:R)*guard g u)*carrier g u)*(a-d) := by
  rw [←markedC_value,←mixedC_value,←anti_factor_read]
  let k := biValue g u markedC
  let m := biValue g u mixedC
  have hz : 2*k.zz-m.zz=0 := by
    have h := of_check g u (anti_integer_check 0)
    change Kronecker.value g u (intC 2)*k.zz-m.zz=Kronecker.value g u (intC 0) at h
    simpa only [intC_value,Int.cast_ofNat,Int.cast_zero] using h
  have ha : 2*k.xz-m.xz=Kronecker.value g u antiFactorC := by
    have h := of_check g u (anti_integer_check 1)
    change Kronecker.value g u (intC 2)*k.xz-m.xz=Kronecker.value g u antiFactorC at h
    simpa only [intC_value,Int.cast_ofNat] using h
  have hd : 2*k.zx-m.zx=-Kronecker.value g u antiFactorC := by
    have h := of_check g u (anti_integer_check 2)
    change Kronecker.value g u (intC 2)*k.zx-m.zx=
      Kronecker.value g u (intC (-1))*Kronecker.value g u antiFactorC at h
    simpa only [intC_value,Int.cast_ofNat,Int.cast_neg,Int.cast_one,neg_one_mul] using h
  have ht : 2*k.xx-m.xx=0 := by
    have h := of_check g u (anti_integer_check 3)
    change Kronecker.value g u (intC 2)*k.xx-m.xx=Kronecker.value g u (intC 0) at h
    simpa only [intC_value,Int.cast_ofNat,Int.cast_zero] using h
  change 2*k.eval ⟨a,1⟩ ⟨d,1⟩-m.eval ⟨a,1⟩ ⟨d,1⟩=_
  simp only [Bi.eval,mul_one]
  linear_combination hz+a*ha+d*hd+a*d*ht

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic.RegularOpening
