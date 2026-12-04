module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveFourthCofactors
public import RKCert.ReviewedNative.SDIRK8ValuationClockUniversal
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Match the archived scalar equation to the already checked
symmetric clock tensor. The equality is over the coefficient field
and uses only the stated diagonal and ratio-guard nonvanishing. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open SmallProjectiveCubicCut RegularClock RegularClock.SymmetricSource RegularClock.KroneckerSource

variable {K : Type*} [Field K]

def archiveClockCurve (g u v : K) : K :=
  let q:=archivePrimitiveCofactors g u v
  (q 0*q 3-q 1*q 2)/ratioGuard g u v

variable [CharZero K]

theorem archive_clock_curve_cofactor (g u v : K) (ng : g≠0) :
    archiveClockCurve g u v=(4:K)^12*((ratioGuard g u v)⁻¹)^3*integralCofactor g u v := by
  let h:=ratioGuard g u v
  let r:=integralRows g u v
  let q:=archivePrimitiveCofactors g u v
  let a:=r 0
  let b:=r 1
  let c:=r 2
  have signed := archived_deleted_columns_signed r
  have m0 : archiveDeletedColumns r 0= -(Segre.minor3 a b c):=congrFun signed 0
  have m1 : archiveDeletedColumns r 1= -(Segre.minor1 a b c):=congrFun signed 1
  have m2 : archiveDeletedColumns r 2= -(Segre.minor2 a b c):=congrFun signed 2
  have m3 : archiveDeletedColumns r 3= -(Segre.minor0 a b c):=congrFun signed 3
  have scaled (j : Fin 4) : q j=h⁻¹*((4:K)^6*archiveDeletedColumns r j) := by
    change h⁻¹*archivedRawClockCofactors g u v j=_
    rw [archive_clock_cofactor_scale g u v ng j]
  change (q 0*q 3-q 1*q 2)/h=(4:K)^12*(h⁻¹)^3*Segre.gate a b c
  rw [scaled 0,scaled 1,scaled 2,scaled 3,m0,m1,m2,m3,Segre.gate,div_eq_mul_inv]
  ring

/-- Only the literal common guard is canceled. No valuation,
individual cofactor, or incidence-rank condition is used. -/
theorem archive_clock_curve_tensor (g u v : K) (ng : g≠0) (guard : ratioGuard g u v≠0) :
    archiveClockCurve g u v=(2:K)^46*7^4*tensorValue g (u+v) (u*v) coefficients := by
  let h:=ratioGuard g u v
  let t:=tensorValue g (u+v) (u*v) coefficients
  have pay : integralCofactor g u v=(10070523904:K)*h^3*t := by
    have eq:=full_clock_identity g u v
    rw [integralGuard_field] at eq
    exact eq
  have one : (h⁻¹)^3*h^3=1 := by
    rw [←mul_pow,inv_mul_cancel₀ (show h≠0 from guard),one_pow]
  have factor : (4:K)^12*10070523904=(2:K)^46*7^4 := by norm_num
  change archiveClockCurve g u v=(2:K)^46*7^4*t
  rw [archive_clock_curve_cofactor g u v ng,pay]
  change (4:K)^12*(h⁻¹)^3*((10070523904:K)*h^3*t)=_
  calc
    _=((4:K)^12*10070523904)*((h⁻¹)^3*h^3)*t:=by ring
    _=_:=by rw [one,mul_one,factor]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
