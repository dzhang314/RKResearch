module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveDividedRows
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveQ0Factor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Three small exact rear identities pay the complete vertical
opening factor independently of the front clock, the cofactors,
the clean quadratic relation, and any coefficient specialization. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open ArchiveQ0

variable {R : Type*} [CommRing R]

def verticalFactor (c : Fin 3) (v : R) : R := ![v^3,(v-1)^2,v-2] c
def verticalEll (c : Fin 3) : R := ![3,2,1] c

theorem vertical_factor_dvd_guard (c : Fin 3) (v : R) :
    verticalFactor c v∣rearGuard v := by
  fin_cases c
  · exact ⟨(v-1)^2*(v-2),by simp [verticalFactor,rearGuard,mul_assoc]⟩
  · exact ⟨v^3*(v-2),by simp [verticalFactor,rearGuard,mul_comm,mul_left_comm,mul_assoc]⟩
  · exact ⟨v^3*(v-1)^2,by simp [verticalFactor,rearGuard];ring⟩

theorem verticalFactor_map {S : Type*} [CommRing S] (f : R→+*S) (c : Fin 3) (v : R) :
    f (verticalFactor c v)=verticalFactor c (f v) := by
  fin_cases c <;> simp [verticalFactor,map_ofNat]

def verticalShiftQuot (g v : R) (c : Fin 3) : Fin 4→R :=
  ![![2*g^3*(v-1),-2*g^2*(2*v-3),2*g*(v-2),0],
    ![2*g^3*v^2,-4*g^2*v*(v-1),2*g*(v-1)*(v-2),2*(v-2)],
    ![2*g^3*v^2*(v-1),-2*g^2*v*(2*v-1)*(v-2),
      -2*g*v*(2*v-1)+2*g*(v-1)^2*(v-2),4*(v-1)^2]] c

theorem rear_shift_vertical_factor (g v : R) (c : Fin 3) (i : Fin 4) :
    rearShift g v i=verticalEll c*rearHop g v i+
      verticalFactor c v*verticalShiftQuot g v c i := by
  fin_cases c <;> fin_cases i <;>
    simp [verticalEll,verticalFactor,verticalShiftQuot,rearShift,rearHop,rearClock,
      rearHead,cut,a0,a1,a2] <;> ring

def verticalBEQuot (c : Fin 3) (v q y : R) : R :=
  ![(-24-18*v+24*v^2-6*v^3)*q+12*y,
    (-12-38*v-10*v^2+22*v^3-6*v^4)*q+(4+14*v+8*v^2-2*v^3)*y,
    (12+20*v-44*v^2-38*v^3+32*v^4-6*v^5)*q+
      (-4-8*v+12*v^2+16*v^3-4*v^4)*y] c

def verticalZEQuot (c : Fin 3) (v q y : R) : R :=
  ![(-12*(v-1))*q^3+12*(2*v-3)*q^2*y-6*(v-2)*q*y^2,
    (-12*v^2)*q^3+24*v*(v-1)*q^2*y-6*(v-1)*(v-2)*q*y^2-2*(v-2)*y^3,
    (-12*v^2*(v-1))*q^3+12*v*(2*v-1)*(v-2)*q^2*y+
      (-6*(v-1)^2*(v-2)+6*v*(2*v-1))*q*y^2-4*(v-1)^2*y^3] c

theorem vertical_BE_factor (c : Fin 3) (v q y : R) :
    6*archiveBeta v*archiveFeed v*((3-v)*q-y)+verticalEll c*archiveRearD v q y=
      verticalFactor c v*verticalBEQuot c v q y := by
  fin_cases c <;> simp [verticalEll,verticalFactor,verticalBEQuot,archiveRearD,
    archiveSignedCoefficients,archiveFeed,archiveBeta] <;> ring

theorem vertical_ZE_factor (c : Fin 3) (v q y : R) :
    6*archiveRearT v q y*((3-v)*q-y)+verticalEll c*archiveRearPWithoutBeta v q y=
      verticalFactor c v*verticalZEQuot c v q y := by
  fin_cases c <;> simp [verticalEll,verticalFactor,verticalZEQuot,archiveRearT,
    archiveRearPWithoutBeta,archiveSignedCoefficients,archiveFeed,archiveBeta] <;> ring

theorem archive_divided_vertical_brackets_zero (c : Fin 3) (v q y E O H : R)
    (zero : verticalFactor c v=0) (accelerator : E=-(verticalEll c)*H)
    (follower : O=((3-v)*q-y)*H) :
    archiveDividedBE v q y E O=0 ∧ archiveDividedZE v q y E O=0 := by
  rw [accelerator,follower]
  constructor
  · calc
      _=H*(6*archiveBeta v*archiveFeed v*((3-v)*q-y)+verticalEll c*archiveRearD v q y):=by
        unfold archiveDividedBE;ring
      _=0:=by rw [vertical_BE_factor,zero,zero_mul,mul_zero]
  · calc
      _=H*(6*archiveRearT v q y*((3-v)*q-y)+verticalEll c*archiveRearPWithoutBeta v q y):=by
        unfold archiveDividedZE;ring
      _=0:=by rw [vertical_ZE_factor,zero,zero_mul,mul_zero]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
