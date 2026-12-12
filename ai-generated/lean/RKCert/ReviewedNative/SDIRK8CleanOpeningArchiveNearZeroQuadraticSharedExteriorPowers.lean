module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticScaledExterior
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Six scaled exterior pairs and the rear guard share the
same powers V_i=d^i v^i. After V₂ and V₃, the only extra
power multiplications are V₂², V₂V₃, V₃². All pair and guard
reads below are integer-linear in those six paid powers. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open SmallProjectiveCubicCut
open ArchiveQ0 (rearGuard)
open ArchiveQ0.ExteriorPencil.NormalizedColumns (normalized)
open RKResearch.Certified.PolynomialRankOneConstantColumns (scale)

variable {R : Type*} [CommRing R]

structure QuadraticSharedPowerFit (d v : R) (p : Fin 6→R) : Prop where
  one : p 0=d*v
  two : p 1=d^2*v^2
  three : p 2=d^3*v^3
  four : p 3=d^4*v^4
  five : p 4=d^5*v^5
  six : p 5=d^6*v^6

private theorem shared_power_table (d v : R) (p : Fin 6→R) (fit : QuadraticSharedPowerFit d v p) :
    p=![d*v,d^2*v^2,d^3*v^3,d^4*v^4,d^5*v^5,d^6*v^6] := by
  funext i
  fin_cases i
  · exact fit.one
  · exact fit.two
  · exact fit.three
  · exact fit.four
  · exact fit.five
  · exact fit.six

def quadraticHomogeneousPowerTerms (d : R) (p : Fin 6→R) : Fin 7→R :=
  ![d^6,d^5*p 0,d^4*p 1,d^3*p 2,d^2*p 3,d*p 4,p 5]

/-- In order A², AB, AC, B², BC, C². The six rows reuse the
same tape bank; each is read by shifts/scales and additions. -/
def quadraticSharedPairs (d : R) (p : Fin 6→R) : Fin 6→R :=
  let T:=quadraticHomogeneousPowerTerms d p
  ![4*T 6-8*T 5+4*T 4,
    -8*T 6+28*T 5-28*T 4+8*T 3,
    4*T 6-20*T 5+36*T 4-28*T 3+8*T 2,
    16*T 6-80*T 5+132*T 4-80*T 3+16*T 2,
    -8*T 6+52*T 5-128*T 4+148*T 3-80*T 2+16*T 1,
    4*T 6-32*T 5+104*T 4-176*T 3+164*T 2-80*T 1+16*T 0]

def quadraticSharedGuard (d : R) (p : Fin 6→R) : R :=
  let T:=quadraticHomogeneousPowerTerms d p
  T 6-4*T 5+5*T 4-2*T 3

theorem quadratic_shared_pairs_read (d v : R) (p : Fin 6→R) (fit : QuadraticSharedPowerFit d v p) :
    quadraticSharedPairs d p=quadraticScaledWPairs d (p 0) (p 1) (p 2) := by
  rw [shared_power_table d v p fit]
  funext i
  fin_cases i <;>
    simp [quadraticSharedPairs,quadraticHomogeneousPowerTerms,quadraticScaledWPairs,
      quadraticScaledHeadA,quadraticScaledHeadB,quadraticScaledHeadHalfC] <;> ring

theorem quadratic_shared_guard_read (d v : R) (p : Fin 6→R) (fit : QuadraticSharedPowerFit d v p) :
    quadraticSharedGuard d p=d^6*rearGuard v := by
  rw [shared_power_table d v p fit]
  simp [quadraticSharedGuard,quadraticHomogeneousPowerTerms,rearGuard]
  ring

/-- Alternate direct-pair certificate, with 36 deliberately
retained. It independently removes the guard-only product. -/
theorem quadratic_guard_linear_of_scaled_pairs (d V₁ V₂ V₃ : R) :
    36*quadraticScaledRearGuard d V₁ V₂ V₃=
      17*quadraticScaledWPairs d V₁ V₂ V₃ 2+5*quadraticScaledWPairs d V₁ V₂ V₃ 4+
      2*quadraticScaledWPairs d V₁ V₂ V₃ 5+16*d^3*quadraticScaledHeadHalfC d V₁ V₂ V₃ := by
  simp [quadraticScaledRearGuard,quadraticScaledWPairs,quadraticScaledHeadA,
    quadraticScaledHeadB,quadraticScaledHeadHalfC]
  ring

theorem quadratic_shared_columns_read (g u d v : R) (p : Fin 6→R) (fit : QuadraticSharedPowerFit d v p)
    (i : Fin 4) :
    quadraticScaledColumns g u d (p 0) (quadraticSharedPairs d p) i=
      scale (quadraticColumnScale d i) (normalized g u v i) :=
  quadratic_scaled_columns g u d v (p 0) (p 1) (p 2) (quadraticSharedPairs d p)
    fit.one fit.two fit.three (quadratic_shared_pairs_read d v p fit) i

theorem quadratic_shared_residual_read (g u d v : R) (p : Fin 6→R) (fit : QuadraticSharedPowerFit d v p)
    (i : Fin 3) :
    quadraticScaledResidual g u d (p 0) (quadraticSharedGuard d p)
      (quadraticScaledColumns g u d (p 0) (quadraticSharedPairs d p)) i=
      quadraticResidualScale d i*quadraticNormalizedResidual g u v i :=
  quadratic_scaled_residual g u d v (p 0) (quadraticSharedGuard d p)
    (quadraticScaledColumns g u d (p 0) (quadraticSharedPairs d p))
    fit.one (quadratic_shared_guard_read d v p fit) (quadratic_shared_columns_read g u d v p fit) i

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
