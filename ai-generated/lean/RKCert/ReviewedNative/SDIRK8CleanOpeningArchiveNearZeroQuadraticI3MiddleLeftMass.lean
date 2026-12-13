module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3MiddleLeftMap
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3MiddleLeftMap
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveExteriorPencil
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveConstantColumns
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! The other coordinate in middle slot three uses the same
two rear kernels, with a strict–mass front wedge. There is one
exact diagonal to remove, not the two of the clock coordinate. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial SmallProjectiveCubicCut
open GradedPathHeight.MiddlePencil (rowCross)
open IntegralWord (mass)
open ArchiveQ0 (rearHop rearClock rearHead slotRead rear_slot_read dotFour crossRead wedge)
open ArchiveQ0.FrontSlot (frontForm front_slot_read)
open ArchiveQ0.ExteriorPencil (Vectors Kernels view cross_contract)
open ArchiveQ0.ExteriorPencil.NormalizedColumns (W scaleKernel)
open ArchiveQ0.ExteriorPencil.ConstantColumns (W_map)

variable {R S : Type*} [CommRing R] [CommRing S]

def quadraticI3FrontMomentVector (g u : R) (s : ℕ) (j : Fin 4) : R :=
  dotFour (rearHop g u) (fun i=>(mass (i.val+j.val+s):R))

theorem quadratic_I3_front_mass_read (g u : R) :
    slotRead g u [] 0=quadraticI3FrontMomentVector g u 1 := by
  funext j
  have h:=front_slot_read g u [] 0 j
  rw [quadratic_r0_mass_word_basis g] at h
  exact h

theorem quadratic_I3_front_strict_moment_difference (g u : R) (j : Fin 4) :
    quadraticI3FrontStrict g u j=quadraticI3FrontMomentVector g u 2 j-g*quadraticI3FrontMomentVector g u 1 j := by
  simp only [quadraticI3FrontStrict,quadraticI3FrontMomentVector,quadraticR0StrictMatrix,dotFour]
  ring

def quadraticI3LeftMassWeight (g u : R) : Kernels R :=
  wedge (quadraticI3FrontMomentVector g u 2) (quadraticI3FrontMomentVector g u 1)

def quadraticI3LeftMassPairDot (g u : R) (p : Kernels R) : R :=
  ArchiveQ0.ExteriorPencil.contract (fun i j=>p i j*quadraticI3LeftMassWeight g u i j)

private theorem i3_left_mass_dot_scale (g u d : R) (p : Kernels R) :
    quadraticI3LeftMassPairDot g u (scaleKernel d p)=d*quadraticI3LeftMassPairDot g u p := by
  simp only [quadraticI3LeftMassPairDot,scaleKernel,ArchiveQ0.ExteriorPencil.contract]
  ring

private theorem i3_left_mass_cross_read (g u : R) (p r : Vectors R) :
    crossRead p r (slotRead g u [none] 0) (slotRead g u [] 0)=
      quadraticI3LeftMassPairDot g u (view p r) := by
  rw [quadratic_I3_front_strict_read,quadratic_I3_front_mass_read,cross_contract]
  simp only [quadraticI3LeftMassPairDot,quadraticI3LeftMassWeight,view,ArchiveQ0.ExteriorPencil.contract,
    wedge,quadratic_I3_front_strict_moment_difference]
  ring

private theorem i3_middle_left_mass_row_cross (g u v : R) (q : Fin 4→R) :
    (archiveCofactorMiddle g u v q true).z=
      q 0*crossRead (rearHop g v) (rearClock g v) (slotRead g u [none] 0) (slotRead g u [] 0)-
      q 2*crossRead (rearHop g v) (rearHead g v) (slotRead g u [none] 0) (slotRead g u [] 0) := by
  obtain ⟨t0,t1,t2⟩:=rear_slot_read g u v [none] (by simp) 0
  obtain ⟨m0,m1,m2⟩:=rear_slot_read g u v [] (by simp) 0
  change rowCross (archiveCofactorTable g u v q [none]) (archiveCofactorTable g u v q [])=_
  simp only [rowCross,archiveCofactorTable,archivePairedShift,t0,t1,t2,m0,m1,m2,crossRead]
  ring

def quadraticI3LeftMassCore (g u v q0 q2div : R) : R :=
  q0*quadraticI3LeftMassPairDot g u (quadraticI3RearClockDeflated g (quadraticI3RearPairs v))-
  q2div*quadraticI3LeftMassPairDot g u (W g v)

theorem quadratic_I3_middle_left_z_raw_factor (g u v : R) (q : Fin 4→R) (r : R) (split : q 2=g*r) :
    (archiveCofactorMiddle g u v q true).z=g*quadraticI3LeftMassCore g u v (q 0) r := by
  simp only [i3_middle_left_mass_row_cross,i3_left_mass_cross_read,quadratic_I3_rear_clock_exterior,
    i3_left_mass_dot_scale,split]
  change q 0*(g*quadraticI3LeftMassPairDot g u (quadraticI3RearClockDeflated g (quadraticI3RearPairs v)))-
    (g*r)*quadraticI3LeftMassPairDot g u (W g v)=_
  unfold quadraticI3LeftMassCore
  ring

theorem quadratic_I3_short_deck_left_z (u v : R[X]) (q : Fin 4→R[X]) (h2 : (q 2).coeff 0=0) :
    (quadraticI3ShortDeck u v q 3).z=quadraticI3LeftMassCore X u v (q 0) (q 2).divX := by
  have sh:=X_mul_divX_add (q 2)
  rw [h2,map_zero,add_zero] at sh
  have h:=quadratic_I3_middle_left_z_raw_factor (X:R[X]) u v q (q 2).divX sh.symm
  change ((archiveCofactorMiddle (X:R[X]) u v q true).z).divX=_
  rw [h]
  ext n
  simp only [coeff_divX,coeff_X_mul]

private theorem i3_front_moment_vector_map (f : R→+*S) (g u : R) (s : ℕ) (j : Fin 4) :
    f (quadraticI3FrontMomentVector g u s j)=quadraticI3FrontMomentVector (f g) (f u) s j := by
  simp only [quadraticI3FrontMomentVector,dotFour,map_add,map_mul,map_natCast,i3_left_rear_hop_map]

private theorem i3_left_mass_pair_dot_map (f : R→+*S) (g u : R) (p : Kernels R) :
    f (quadraticI3LeftMassPairDot g u p)=quadraticI3LeftMassPairDot (f g) (f u) (fun i j=>f (p i j)) := by
  simp only [quadraticI3LeftMassPairDot,quadraticI3LeftMassWeight,ArchiveQ0.ExteriorPencil.contract,wedge,
    map_add,map_mul,map_sub,i3_front_moment_vector_map]

theorem quadratic_I3_left_mass_core_map (f : R→+*S) (g u v q0 r : R) :
    f (quadraticI3LeftMassCore g u v q0 r)=quadraticI3LeftMassCore (f g) (f u) (f v) (f q0) (f r) := by
  have w : (fun i j=>f (W g v i j))=W (f g) (f v) := W_map f g v
  simp only [quadraticI3LeftMassCore,map_sub,map_mul,i3_left_mass_pair_dot_map]
  rw [i3_left_rear_deflated_map,w]

def quadraticI3ScaledLeftMassClock (g u d : R) (p : Fin 6→R) : R :=
  quadraticI3LeftMassPairDot g u (quadraticI3RearClockDeflated g (quadraticSharedPairs d p))

def quadraticI3ScaledLeftMassWedge (g u d : R) (p : Fin 6→R) : R :=
  quadraticI3LeftMassPairDot g u (quadraticScaledW g (quadraticSharedPairs d p))

theorem quadratic_I3_left_mass_scaled_dots (g u d v : R) (p : Fin 6→R) (fit : QuadraticSharedPowerFit d v p) :
    quadraticI3ScaledLeftMassClock g u d p=d^6*quadraticI3LeftMassPairDot g u
      (quadraticI3RearClockDeflated g (quadraticI3RearPairs v)) ∧
    quadraticI3ScaledLeftMassWedge g u d p=d^6*quadraticI3LeftMassPairDot g u (W g v) := by
  have hc : quadraticI3RearClockDeflated g (quadraticSharedPairs d p)=
      scaleKernel (d^6) (quadraticI3RearClockDeflated g (quadraticI3RearPairs v)) := by
    rw [i3_left_shared_pair_grade d v p fit]
    funext i j
    fin_cases i <;> fin_cases j <;> simp [quadraticI3RearClockDeflated,scaleKernel,quadraticSkew] <;> ring
  have hw : quadraticScaledW g (quadraticSharedPairs d p)=scaleKernel (d^6) (W g v) := by
    rw [quadratic_shared_pairs_read d v p fit,fit.one,fit.two,fit.three]
    exact quadratic_scaled_W g d v
  constructor
  · rw [quadraticI3ScaledLeftMassClock,hc,i3_left_mass_dot_scale]
  · rw [quadraticI3ScaledLeftMassWedge,hw,i3_left_mass_dot_scale]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
