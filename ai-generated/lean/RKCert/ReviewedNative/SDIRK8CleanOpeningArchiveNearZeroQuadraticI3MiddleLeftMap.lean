module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3MiddleLeftFactor
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticSharedExteriorPowers
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveConstantColumns
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Maps of the two stripped middle kernels, and their common
D^6 scale using already paid powers. No numerical tape is read. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open ArchiveQ0 (a0 a1 a2 rearHop dotFour wedge)
open ArchiveQ0.ExteriorPencil.NormalizedColumns (W scaleKernel)
open ArchiveQ0.ExteriorPencil.ConstantColumns (W_map)

variable {R S : Type*} [CommRing R] [CommRing S]

private theorem i3_left_rear_hop_map (f : R→+*S) (g u : R) (i : Fin 4) :
    f (rearHop g u i)=rearHop (f g) (f u) i := by
  fin_cases i <;> simp [rearHop,a0,a1,a2,map_ofNat]

private theorem i3_left_front_strict_map (f : R→+*S) (g u : R) (j : Fin 4) :
    f (quadraticI3FrontStrict g u j)=quadraticI3FrontStrict (f g) (f u) j := by
  simp only [quadraticI3FrontStrict,dotFour,quadraticR0StrictMatrix,map_add,map_mul,map_sub,
    map_natCast,i3_left_rear_hop_map]

private theorem i3_left_front_deflated_map (f : R→+*S) (g u : R) (j : Fin 4) :
    f (quadraticI3FrontClockDeflated g u j)=quadraticI3FrontClockDeflated (f g) (f u) j := by
  simp only [quadraticI3FrontClockDeflated,dotFour,quadraticR0MassMatrix,a0,a1,a2,
    map_mul,map_sub,map_add,map_neg,map_pow,map_natCast,map_ofNat,map_one,i3_left_rear_hop_map]

private theorem i3_left_rear_deflated_map (f : R→+*S) (g v : R) :
    (fun i j=>f (quadraticI3RearClockDeflated g (quadraticI3RearPairs v) i j))=
      quadraticI3RearClockDeflated (f g) (quadraticI3RearPairs (f v)) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [quadraticI3RearClockDeflated,quadraticI3RearPairs,quadraticSkew,a0,a1,a2,map_ofNat]

private theorem i3_left_pair_dot_map (f : R→+*S) (g u : R) (p : Fin 4→Fin 4→R) :
    f (quadraticI3LeftPairDot g u p)=quadraticI3LeftPairDot (f g) (f u) (fun i j=>f (p i j)) := by
  simp only [quadraticI3LeftPairDot,quadraticI3LeftFrontWeight,ArchiveQ0.ExteriorPencil.contract,wedge,map_sub,map_mul,map_add,
    i3_left_front_deflated_map,i3_left_front_strict_map]

theorem quadratic_I3_left_core_map (f : R→+*S) (g u v q0 r : R) :
    f (quadraticI3LeftCore g u v q0 r)=quadraticI3LeftCore (f g) (f u) (f v) (f q0) (f r) := by
  have w : (fun i j=>f (W g v i j))=W (f g) (f v) := W_map f g v
  simp only [quadraticI3LeftCore,map_sub,map_mul,i3_left_pair_dot_map]
  rw [i3_left_rear_deflated_map,w]

def quadraticI3ScaledLeftClock (g u d : R) (p : Fin 6→R) : R :=
  quadraticI3LeftPairDot g u (quadraticI3RearClockDeflated g (quadraticSharedPairs d p))

def quadraticI3ScaledLeftWedge (g u d : R) (p : Fin 6→R) : R :=
  quadraticI3LeftPairDot g u (quadraticScaledW g (quadraticSharedPairs d p))

private theorem i3_left_shared_pair_grade (d v : R) (p : Fin 6→R) (fit : QuadraticSharedPowerFit d v p) :
    quadraticSharedPairs d p=(fun i=>d^6*quadraticI3RearPairs v i) := by
  rw [quadratic_shared_pairs_read d v p fit,fit.one,fit.two,fit.three]
  funext i
  fin_cases i <;>
    simp [quadraticScaledWPairs,quadraticI3RearPairs,quadraticScaledHeadA,
      quadraticScaledHeadB,quadraticScaledHeadHalfC,a0,a1,a2] <;> ring

theorem quadratic_I3_left_scaled_dots (g u d v : R) (p : Fin 6→R)
    (fit : QuadraticSharedPowerFit d v p) :
    quadraticI3ScaledLeftClock g u d p=d^6*quadraticI3LeftPairDot g u
      (quadraticI3RearClockDeflated g (quadraticI3RearPairs v)) ∧
    quadraticI3ScaledLeftWedge g u d p=d^6*quadraticI3LeftPairDot g u (W g v) := by
  have hc : quadraticI3RearClockDeflated g (quadraticSharedPairs d p)=
      scaleKernel (d^6) (quadraticI3RearClockDeflated g (quadraticI3RearPairs v)) := by
    rw [i3_left_shared_pair_grade d v p fit]
    funext i j
    fin_cases i <;> fin_cases j <;>
      simp [quadraticI3RearClockDeflated,scaleKernel,quadraticSkew] <;> ring
  have hw : quadraticScaledW g (quadraticSharedPairs d p)=scaleKernel (d^6) (W g v) := by
    rw [quadratic_shared_pairs_read d v p fit,fit.one,fit.two,fit.three]
    exact quadratic_scaled_W g d v
  constructor
  · rw [quadraticI3ScaledLeftClock,hc,quadratic_I3_left_pair_dot_scale]
  · rw [quadraticI3ScaledLeftWedge,hw,quadratic_I3_left_pair_dot_scale]

theorem quadratic_I3_left_heads_at_radical (a z : R) (ha : a^2=2) (h : z^3-9*z=2*a) :
    a0 (1:R) (1+a)=8+3*(z^3-9*z) ∧
    a1 (1:R) (1+a)= -2-2*(z^3-9*z) ∧
    a2 (1+a)= -4+2*(z^3-9*z) := by
  rw [h]
  refine ⟨?_,?_,?_⟩ <;> simp only [a0,a1,a2,one_pow,one_mul]
  · linear_combination (2*a+4)*ha
  · linear_combination (-2-4*a)*ha
  · linear_combination (2*a-2)*ha

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
