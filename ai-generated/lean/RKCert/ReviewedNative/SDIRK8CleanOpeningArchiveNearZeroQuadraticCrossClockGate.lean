module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveHistoricalExactFits
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticSparseMomentReads
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The exact stock clock after removing the two crossed powers.
Only the diagonal is cancelled. The two wScale factors are
retained, so the same algebra is valid before center specialization. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open SmallProjectiveCubicCut
open ArchiveQ0 (readTerminal basisMoment)
open ArchiveQ0.FrontSlot (wordBasis)
open ArchiveQ0.ExteriorPencil (Kernels Y addKernel)
open ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns (wScale jScale)
open VerticalCenter2Model (gateOf)
open VerticalHistorical (historicalUnprimitiveGate raw_gate_as_historical_unprimitive)
open IntegralWord (affine mass)
open RKResearch.Certified.PolynomialFourColumnGuard
open RKResearch.Certified.PolynomialRankOneConstantColumns

variable {R : Type*} [CommRing R]

theorem quadratic_Y_E13_E13 :
    Y (0:R) quadraticCrossE13 quadraticCrossE13=⟨-1456,-17472,-8736⟩ := by
  rw [←quadratic_pair_kernel_E13,quadratic_Y_zero_simple 1 3 1 3 (by decide) (by decide)]
  norm_num [quadraticPairMinor,addKernel,wordBasis,affine,readTerminal,basisMoment,mass,Nat.factorial]

theorem quadratic_Y_E13_E03 :
    Y (0:R) quadraticCrossE13 (quadraticPairKernel 0 3)=⟨-12096,-133056,-72576⟩ := by
  rw [←quadratic_pair_kernel_E13,quadratic_Y_zero_simple 1 3 0 3 (by decide) (by decide)]
  norm_num [quadraticPairMinor,addKernel,wordBasis,affine,readTerminal,basisMoment,mass,Nat.factorial]

def quadraticCrossGateColumns (g : R) (p q w z : Kernels R) : Fin 4→Segre.Col R :=
  ![Y g p q,scale (-1) (Y g w q),scale (-1) (Y g p z),Y g w z]

def quadraticDeflatedCrossKernel (g v : R) : Kernels R :=
  addKernel (scaleKernel g (quadraticCrossSecond g v))
    (scaleKernel (quadraticCrossFirst v) quadraticCrossE13)

theorem quadratic_cross_divided_shape (g v : R) :
    quadraticCross g v=scaleKernel g (quadraticDeflatedCrossKernel g v) := by
  rw [quadratic_cross_shape]
  funext i j
  simp only [quadraticDeflatedCrossKernel,scaleKernel,addKernel]
  ring

private theorem gate_shift (s t : R) (z : Fin 4→Segre.Col R) :
    gateOf (cofactors (shift s t z))=gateOf (cofactors z) := by
  let q:=cofactors (shift s t z)
  have e : gateOf (undo s t q)=gateOf q := by
    simp [gateOf,undo]
    ring
  exact e.symm.trans (congrArg gateOf (cofactors_shift s t z).symm)

private theorem gate_guard (g du dv : R) (z : Fin 4→Segre.Col R) :
    gateOf (cofactors (guardColumns g du dv z))=(g^2*du*dv)^3*gateOf (cofactors z) := by
  rw [cofactors_guard_columns]
  simp [gateOf,guardCofactors]
  ring

private theorem crossed_columns_as_shift (g u v : R) :
    quadraticCrossGateColumns g (quadraticCross g u) (quadraticCross g v) (W g u) (W g v)=
      shift (jScale u) (jScale v) (guardColumns 1 (wScale u) (wScale v) (normalized g u v)) := by
  funext i
  fin_cases i <;>
    simp [quadraticCrossGateColumns,quadraticCross,normalized,shift,guardColumns,
      Y_sub_left,Y_sub_right,Y_scale_left,Y_scale_right,subColumn,
      PolynomialRankOneConstantColumns.add,scale] <;> congr 1 <;> ring
  all_goals simp

private theorem crossed_columns_as_guard (g u v : R) :
    quadraticCrossGateColumns g (quadraticCross g u) (quadraticCross g v) (W g u) (W g v)=
      guardColumns g 1 1
        (quadraticCrossGateColumns g (quadraticDeflatedCrossKernel g u) (quadraticDeflatedCrossKernel g v)
          (W g u) (W g v)) := by
  rw [quadratic_cross_divided_shape g u,quadratic_cross_divided_shape g v]
  funext i
  fin_cases i <;>
    simp [quadraticCrossGateColumns,guardColumns,Y_scale_left,Y_scale_right,scale] <;>
    congr 1 <;> ring
  all_goals simp

/-- The factor on the clock is retained as a literal scalar
times the stock tensor, not the archived section guard. -/
theorem quadratic_deflated_clock_gate [IsDomain R] (g u v : R) (live : g≠0) :
    (wScale u*wScale v)^3*historicalUnprimitiveGate g u v=
      gateOf (cofactors
        (quadraticCrossGateColumns g (quadraticDeflatedCrossKernel g u) (quadraticDeflatedCrossKernel g v)
          (W g u) (W g v))) := by
  let p:=quadraticCrossGateColumns g (quadraticDeflatedCrossKernel g u) (quadraticDeflatedCrossKernel g v)
    (W g u) (W g v)
  have h := congrArg (fun z : Fin 4→Segre.Col R => gateOf (cofactors z))
    ((crossed_columns_as_shift g u v).symm.trans (crossed_columns_as_guard g u v))
  change gateOf (cofactors (shift (jScale u) (jScale v)
      (guardColumns 1 (wScale u) (wScale v) (normalized g u v))))=
    gateOf (cofactors (guardColumns g 1 1 p)) at h
  rw [gate_shift,gate_guard,gate_guard] at h
  simp only [one_pow,one_mul,mul_one] at h
  have stock : gateOf (cofactors (normalized g u v))=g^6*historicalUnprimitiveGate g u v :=
    raw_gate_as_historical_unprimitive g u v
  rw [stock] at h
  change (wScale u*wScale v)^3*historicalUnprimitiveGate g u v=gateOf (cofactors p)
  apply mul_left_cancel₀ (pow_ne_zero 6 live)
  calc
    _=(wScale u*wScale v)^3*(g^6*historicalUnprimitiveGate g u v) := by ring
    _=(g^2)^3*gateOf (cofactors p) := h
    _=_ := by ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
