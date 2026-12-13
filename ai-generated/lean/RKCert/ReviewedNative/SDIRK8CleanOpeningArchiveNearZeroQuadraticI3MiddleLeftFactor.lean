module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortDeck
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticR0ClockPolarBank
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveExteriorPencil
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! The first coordinate of stock middle slot three has two exact
diagonal factors when q₂ has one. The front-clock difference and
the rear exterior factor are both division-free. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial SmallProjectiveCubicCut
open GradedPathHeight.MiddlePencil (rowCross)
open IntegralWord (mass)
open ArchiveQ0 (a0 a1 a2 rearHop rearClock rearHead slotRead rear_slot_read dotFour crossRead wedge)
open ArchiveQ0.FrontSlot (frontForm front_slot_read)
open ArchiveQ0.ExteriorPencil (Vectors Kernels view contract cross_contract)
open ArchiveQ0.ExteriorPencil.NormalizedColumns (W scaleKernel)

variable {R : Type*} [CommRing R]

def quadraticI3FrontStrict (g u : R) (j : Fin 4) : R :=
  dotFour (rearHop g u) (fun i=>quadraticR0StrictMatrix g i j)

theorem quadratic_I3_front_strict_read (g u : R) :
    slotRead g u [none] 0=quadraticI3FrontStrict g u := by
  funext j
  have t:=front_slot_read g u [none] 0 j
  rw [quadratic_r0_strict_word_basis g] at t
  exact t

def quadraticI3FrontClockDeflated (g u : R) (j : Fin 4) : R :=
  let A:=a0 (1:R) u
  let B:=a1 (1:R) u
  let D:=a2 u
  4*dotFour (rearHop g u) (fun i=>quadraticR0MassMatrix i j)-
    3*(-(g^2)*A)*(mass (0+j.val+2):R)-
    2*(g*(A-B))*(mass (1+j.val+2):R)-
    (B-D)*(mass (2+j.val+2):R)

theorem quadratic_I3_front_clock_split (g u : R) :
    slotRead g u [some 0] 0=
      (fun j=>4*quadraticI3FrontStrict g u j+g*quadraticI3FrontClockDeflated g u j) := by
  funext j
  have c:=front_slot_read g u [some 0] 0 j
  rw [quadratic_r0_clock_word_basis g] at c
  rw [c]
  simp [quadraticI3FrontStrict,quadraticI3FrontClockDeflated,quadraticR0ClockMatrix,quadraticR0StrictMatrix,
    quadraticR0MassMatrix,frontForm,dotFour,rearHop,a0,a1] <;> ring

def quadraticI3RearPairs (v : R) : Fin 6→R :=
  let A:=a0 (1:R) v
  let B:=a1 (1:R) v
  let D:=a2 v
  ![A^2,A*B,A*D,B^2,B*D,D^2]

def quadraticI3RearClockDeflated (g : R) (s : Fin 6→R) : Kernels R :=
  quadraticSkew (-(g^4)*s 0) (-2*g^3*s 1) (-3*g^2*s 2)
    (g^2*(s 1+s 2-2*s 3)) (g*(2*s 2-3*s 4)) (s 4-3*s 5)

theorem quadratic_I3_rear_clock_exterior (g v : R) :
    view (rearHop g v) (rearClock g v)=
      scaleKernel g (quadraticI3RearClockDeflated g (quadraticI3RearPairs v)) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [view,wedge,rearHop,rearClock,a0,a1,scaleKernel,
      quadraticI3RearClockDeflated,quadraticI3RearPairs,quadraticSkew] <;> ring

def quadraticI3LeftFrontWeight (g u : R) : Kernels R :=
  wedge (quadraticI3FrontStrict g u) (quadraticI3FrontClockDeflated g u)

def quadraticI3LeftPairDot (g u : R) (r : Kernels R) : R :=
  contract (fun i j=>r i j*quadraticI3LeftFrontWeight g u i j)

theorem quadratic_I3_left_pair_dot_scale (g u c : R) (r : Kernels R) :
    quadraticI3LeftPairDot g u (scaleKernel c r)=c*quadraticI3LeftPairDot g u r := by
  simp only [quadraticI3LeftPairDot,scaleKernel,ArchiveQ0.ExteriorPencil.contract]
  ring

private theorem i3_left_cross_read (g u : R) (p r : Vectors R) :
    crossRead p r (slotRead g u [none] 0) (slotRead g u [some 0] 0)=
      g*quadraticI3LeftPairDot g u (view p r) := by
  rw [quadratic_I3_front_clock_split,quadratic_I3_front_strict_read,cross_contract]
  simp only [quadraticI3LeftPairDot,quadraticI3LeftFrontWeight,view,ArchiveQ0.ExteriorPencil.contract,wedge]
  ring

private theorem i3_middle_left_row_cross (g u v : R) (q : Fin 4→R) :
    (archiveCofactorMiddle g u v q true).x=
      q 0*crossRead (rearHop g v) (rearClock g v) (slotRead g u [none] 0) (slotRead g u [some 0] 0)-
      q 2*crossRead (rearHop g v) (rearHead g v) (slotRead g u [none] 0) (slotRead g u [some 0] 0) := by
  obtain ⟨t0,t1,t2⟩:=rear_slot_read g u v [none] (by simp) 0
  obtain ⟨c0,c1,c2⟩:=rear_slot_read g u v [some 0] (by simp) 0
  change rowCross (archiveCofactorTable g u v q [none]) (archiveCofactorTable g u v q [some 0])=_
  simp only [rowCross,archiveCofactorTable,archivePairedShift,t0,t1,t2,c0,c1,c2,crossRead]
  ring

def quadraticI3LeftCore (g u v q0 q2div : R) : R :=
  q0*quadraticI3LeftPairDot g u (quadraticI3RearClockDeflated g (quadraticI3RearPairs v))-
  q2div*quadraticI3LeftPairDot g u (W g v)

theorem quadratic_I3_middle_left_raw_factors (g u v : R) (q : Fin 4→R) (r : R)
    (split : q 2=g*r) :
    (archiveCofactorMiddle g u v q true).x=g^2*quadraticI3LeftCore g u v (q 0) r := by
  simp only [i3_middle_left_row_cross,i3_left_cross_read,quadratic_I3_rear_clock_exterior,
    quadratic_I3_left_pair_dot_scale,split]
  change q 0*(g*(g*quadraticI3LeftPairDot g u
      (quadraticI3RearClockDeflated g (quadraticI3RearPairs v))))-
    (g*r)*(g*quadraticI3LeftPairDot g u (W g v))=_
  unfold quadraticI3LeftCore
  ring

theorem quadratic_I3_short_deck_left_x (u v : R[X]) (q : Fin 4→R[X])
    (h2 : (q 2).coeff 0=0) :
    (quadraticI3ShortDeck u v q 3).x=
      (X:R[X])*quadraticI3LeftCore X u v (q 0) (q 2).divX := by
  have sh:=X_mul_divX_add (q 2)
  rw [h2,map_zero,add_zero] at sh
  have e:=quadratic_I3_middle_left_raw_factors (X:R[X]) u v q (q 2).divX sh.symm
  change ((archiveCofactorMiddle (X:R[X]) u v q true).x).divX=_
  rw [e]
  ext n
  rw [coeff_divX,pow_two,mul_assoc,coeff_X_mul]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
