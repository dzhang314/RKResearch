module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveParameters
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The archive incidence with the extra nodal coordinate removed
from E and the visible rear beta removed from columns 1 and 2.
These are polynomial definitions, not divisions by evaluated coordinates. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open SmallProjectiveCubicCut IntegralWord CubicReads DelayedRatio

section Ring
variable {R : Type*} [CommRing R]

def archiveDividedE (g v : R) (p : Fin 6→Pair R) (i : Fin 4) : R :=
  signedArchiveFlow g v (some (p 5)::archivePairWord p i) 0

def archiveRearPWithoutBeta (v q y : R) : R :=
  let t:=archiveSignedCoefficients v
  (-6*t 0)*q^3+6*(t 0-t 1)*q^2*y+(3*t 1-6*t 2)*q*y^2+2*t 2*y^3

def archiveDividedBE (v q y e f : R) : R :=
  6*archiveBeta v*archiveFeed v*f-archiveRearD v q y*e

def archiveDividedZE (v q y e f : R) : R :=
  6*archiveRearT v q y*f-archiveRearPWithoutBeta v q y*e

def archiveDividedRow (g v : R) (a : Fin 3→R) (ε : R)
    (p : Fin 6→Pair R) (rho : Pair R) (i : Fin 4) : Fin 3→R :=
  let x:=p (archiveOpeningIndex i)
  let q:=g*x.z
  let y:=x.z-x.x
  let e:=archiveDividedE g v p i
  let f:=archiveParameterO g v p i
  let B:=archiveDividedBE v q y e f
  let Z:=archiveDividedZE v q y e f
  let P:=if i=3 then archiveFifthNumerator a x.x q (p 2).x (g*(p 2).z) rho.x rho.z
    else archiveForwardP a x.x q
  let W:=if i=3 then ε*(g*(p 2).z)*rho.x else ε
  ![P*B,W*q*Z,W*y*Z]

def archiveDividedColumnScale (v : R) : Fin 3→R := ![1,archiveBeta v,archiveBeta v]

theorem archive_rear_P_beta (v q y : R) :
    archiveRearP v q y=archiveBeta v*archiveRearPWithoutBeta v q y := by
  unfold archiveRearP archiveRearPWithoutBeta
  ring

theorem archive_divided_ZE_beta (v q y e f : R) :
    archiveBeta v*archiveDividedZE v q y e f=
      6*archiveBeta v*archiveRearT v q y*f-archiveRearP v q y*e := by
  rw [archive_rear_P_beta]
  unfold archiveDividedZE
  ring

theorem archive_divided_row_forward_scale (g v k : R) (a : Fin 3→R) (ε : R)
    (p : Fin 6→Pair R) (rho : Pair R) (i : Fin 4) :
    archiveDividedRow g v (fun j=>k*a j) (k*ε) p rho i=
      fun j=>k*archiveDividedRow g v a ε p rho i j := by
  funext j
  by_cases fourth : i=3
  · fin_cases j <;> simp [archiveDividedRow,fourth,archiveFifthNumerator,archiveForwardP,
      archiveForwardT] <;> ring
  · fin_cases j <;> simp [archiveDividedRow,fourth,archiveForwardP] <;> ring

theorem incidenceDet_row_column_scale (w z : Fin 3→R) (M : Fin 3→Fin 3→R) :
    incidenceDet (fun i j=>w i*(z j*M i j))=
      (w 0*w 1*w 2)*(z 0*z 1*z 2)*incidenceDet M := by
  unfold incidenceDet
  ring

end Ring

variable {K : Type*} [Field K] [CharZero K]

/-- Unequal E/O weights replace the old common nodal scale:
E has weight sigma and O has weight q*sigma. Only the already
paid physical beta guard, not q, is required. -/
theorem archive_divided_brackets_scale (v q y Y e f E O m σ : K)
    (clock : y=q*Y) (live : beta v≠0) (eread : m*e=σ*E) (fread : m*f=q*σ*O) :
    m*archiveDividedBE v q y e f =
      (6*beta v*q*σ)*(feed v*O-signedCorrection v Y*E) ∧
    beta v*(m*archiveDividedZE v q y e f)=
      (6*beta v*q^3*σ)*(quadraticMark (signedCoefficients v) Y*O-
        integratedStrictMark (signedCoefficients v) Y*E) := by
  have unitRead:=archive_rear_brackets_scale v q y Y 1 0 1 0 1 1 clock live
    (by simp) (by simp)
  have dval : archiveRearD v q y=6*beta v*q*signedCorrection v Y := by
    have h:=unitRead.1
    change 1*(6*beta v*feed v*q*0-archiveRearD v q y*1)=
      (6*beta v*q*1)*(feed v*0-signedCorrection v Y*1) at h
    linear_combination -h
  have pval : archiveRearP v q y=6*beta v*q^3*integratedStrictMark (signedCoefficients v) Y := by
    have h:=unitRead.2
    change 1*(6*beta v*q*archiveRearT v q y*0-archiveRearP v q y*1)=
      (6*beta v*q^3*1)*(quadraticMark (signedCoefficients v) Y*0-
        integratedStrictMark (signedCoefficients v) Y*1) at h
    linear_combination -h
  have tval : archiveRearT v q y=q^2*quadraticMark (signedCoefficients v) Y := by
    rw [clock]
    change signedCoefficients v 0*q^2+signedCoefficients v 1*q*(q*Y)+
      signedCoefficients v 2*(q*Y)^2=
        q^2*(signedCoefficients v 0+signedCoefficients v 1*Y+signedCoefficients v 2*Y^2)
    ring
  constructor
  · change m*(6*beta v*feed v*f-archiveRearD v q y*e)=_
    rw [dval]
    linear_combination (6*beta v*feed v)*fread-(6*beta v*q*signedCorrection v Y)*eread
  · calc
      _=m*(archiveBeta v*archiveDividedZE v q y e f):=by
        change beta v*(m*archiveDividedZE v q y e f)=m*(beta v*archiveDividedZE v q y e f)
        ring
      _=m*(6*beta v*archiveRearT v q y*f-archiveRearP v q y*e):=
        congrArg (fun z:K=>m*z) (archive_divided_ZE_beta v q y e f)
      _=_:=by
        rw [tval,pval]
        linear_combination (6*beta v*q^2*quadraticMark (signedCoefficients v) Y)*fread-
          (6*beta v*q^3*integratedStrictMark (signedCoefficients v) Y)*eread

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
