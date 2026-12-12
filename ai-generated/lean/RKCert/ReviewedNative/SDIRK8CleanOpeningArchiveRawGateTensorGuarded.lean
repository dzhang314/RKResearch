module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2RawGate
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveCurve
import Mathlib.Tactic.Ring

@[expose] public section

/-! Compare the raw normalized exterior gate with the original
clock tensor on the guarded characteristic-zero field. This
accounts for the exact global scale, before extending off the
guarded chart. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Model
open RegularClock RegularClock.KroneckerSource SmallProjectiveCubicCut ArchiveQ0
open ArchiveQ0.ExteriorPencil.ReducedDeck

variable {K : Type*} [Field K] [CharZero K]

theorem raw_gate_tensor_guarded (g u v : K) (ng : g≠0) (guard : ratioGuard g u v≠0) :
    rawGate g u v=(2:K)^46*7^4*g^6*tensorValue g (u+v) (u*v) SymmetricSource.coefficients := by
  let q:=archivePrimitiveCofactors g u v
  let h:=ratioGuard g u v
  let r:=archiveRawNormalizedR g u v
  let d:=g^2*rearGuard u*rearGuard v
  have hf : h=g^4*rearGuard u*rearGuard v := by
    unfold h ratioGuard rearGuard
    ring
  have live : d≠0 := by
    intro e
    apply guard
    change h=0
    calc
      h=g^2*d := by rw [hf]; unfold d; ring
      _=0 := by rw [e,mul_zero]
  have qgate : gateOf q=h*archiveClockCurve g u v := by
    change gateOf q=h*(gateOf q/h)
    rw [mul_comm h,div_mul_cancel₀ _ guard]
  have dgate : gateOf (reducedCofactors g u v r)=g^4*gateOf q := by
    change gateOf (reducedCofactors g u v (archiveRawNormalizedR g u v))=_
    rw [archive_raw_reduced_primitive g u v guard]
    change (g^2*q 0)*(g^2*q 3)-(g^2*q 1)*(g^2*q 2)=g^4*(q 0*q 3-q 1*q 2)
    ring
  apply mul_left_cancel₀ live
  calc
    _=gateOf (reducedCofactors g u v r) := (reduced_gate_scale g u v r).symm
    _=g^4*gateOf q := dgate
    _=g^4*(h*archiveClockCurve g u v) := by rw [qgate]
    _=_ := by
      rw [archive_clock_curve_tensor g u v ng guard,hf]
      unfold d
      ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Model
