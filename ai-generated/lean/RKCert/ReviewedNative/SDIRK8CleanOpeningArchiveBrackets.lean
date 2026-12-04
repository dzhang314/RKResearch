module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNodal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The literal homogeneous rear brackets of the archived four-row
incidence, and their common scalar transport. No nodal denominator
or row scale is inverted. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open SmallProjectiveCubicCut DelayedRatio

section Archive
variable {R : Type*} [CommRing R]

def archiveBeta (v : R) := 1+2*v-v^2
def archiveFeed (v : R) := 4*v-archiveBeta v*(2-v)
def archiveSignedCoefficients (v : R) : Fin 3→R :=
  ![2*(3*v-2)*(1+v)-2*archiveFeed v,-2*(3*v-2)*(2+v)+4*archiveFeed v,
    2*(3*v-2)-archiveFeed v]

def archiveRearD (v q y : R) :=
  let B:=archiveBeta v
  let k:=archiveFeed v
  let t:=archiveSignedCoefficients v
  (-6*k-3*B*t 1-2*t 2*(B-1))*q+(6*k-2*t 2*(B+1))*y

def archiveRearP (v q y : R) :=
  let B:=archiveBeta v
  let t:=archiveSignedCoefficients v
  (-6*B*t 0)*q^3+(6*B*(t 0-t 1))*q^2*y+(3*B*t 1-6*B*t 2)*q*y^2+2*B*t 2*y^3

def archiveRearT (v q y : R) :=
  let t:=archiveSignedCoefficients v
  t 0*q^2+t 1*q*y+t 2*y^2

def archivedBE (v q y e f : R) :=
  6*archiveBeta v*archiveFeed v*q*f-archiveRearD v q y*e

def archivedZE (v q y e f : R) :=
  6*archiveBeta v*q*archiveRearT v q y*f-archiveRearP v q y*e

end Archive

variable {K : Type*} [Field K] [CharZero K]

theorem archive_rear_brackets_scale (v q y Y e f E O m σ : K)
    (clock : y=q*Y) (live : beta v≠0) (eread : m*e=σ*E) (fread : m*f=σ*O) :
    m*archivedBE v q y e f =
      (6*beta v*q*σ)*(feed v*O-signedCorrection v Y*E) ∧
    m*archivedZE v q y e f =
      (6*beta v*q^3*σ)*(quadraticMark (signedCoefficients v) Y*O-
        integratedStrictMark (signedCoefficients v) Y*E) := by
  let t:=signedCoefficients v
  let k:=feed v
  let B:=beta v
  have d : archiveRearD v q y=6*B*q*signedCorrection v Y := by
    rw [clock]
    change (-6*k-3*B*t 1-2*t 2*(B-1))*q+(6*k-2*t 2*(B+1))*(q*Y)=
      6*B*q*(k*((Y-1)/B)-t 1/2-t 2*(1+Y+(Y-1)/B)/3)
    field_simp [show B≠0 from live]
    ring
  have p : archiveRearP v q y=6*B*q^3*integratedStrictMark t Y := by
    rw [clock]
    change (-6*B*t 0)*q^3+(6*B*(t 0-t 1))*q^2*(q*Y)+
      (3*B*t 1-6*B*t 2)*q*(q*Y)^2+2*B*t 2*(q*Y)^3 =
      6*B*q^3*(-(t 0)+(t 0-t 1)*Y+(t 1/2-t 2)*Y^2+(t 2/3)*Y^3)
    ring
  have tval : archiveRearT v q y=q^2*quadraticMark t Y := by
    rw [clock]
    change t 0*q^2+t 1*q*(q*Y)+t 2*(q*Y)^2=q^2*(t 0+t 1*Y+t 2*Y^2)
    ring
  constructor
  · unfold archivedBE
    rw [d]
    change m*(6*B*k*q*f-(6*B*q*signedCorrection v Y)*e)=
      (6*B*q*σ)*(k*O-signedCorrection v Y*E)
    linear_combination (6*B*k*q)*fread-(6*B*q*signedCorrection v Y)*eread
  · unfold archivedZE
    rw [p,tval]
    change m*(6*B*q*(q^2*quadraticMark t Y)*f-(6*B*q^3*integratedStrictMark t Y)*e)=
      (6*B*q^3*σ)*(quadraticMark t Y*O-integratedStrictMark t Y*E)
    linear_combination (6*B*q^3*quadraticMark t Y)*fread-
      (6*B*q^3*integratedStrictMark t Y)*eread

variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- At a literal pair of homogeneous clock coordinates the two rear
brackets carry the separate indicated powers of g*d. No clock pair
is assumed nonzero. -/
theorem actual_archive_rear_brackets (F : Frame A b g) (ng : g≠0)
    (pairs : Fin 6→Pair K) (i : Fin 4)
    (valid : ∀ j,(pairs j).x=(pairs j).z*nodes A (stageDeck F 6 (by decide) j))
    (live : beta (F.u/g)≠0) :
    let r:=(pairs ⟨i.val,by have h:=i.isLt;omega⟩)
    let q:=g*r.z
    let y:=r.z-r.x
    let Y:=oppositeClock A g (F.spine.node (firstFourSite i))
    let v:=F.u/g
    let e:=archivedNodalE F pairs i
    let f:=archivedNodalO F pairs i
    let E:=scalarAcceleratorRead F i
    let O:=scalarFollowerRead F i
    let σ:=archivedNodalScale F pairs i
    g^3*archivedBE v q y e f=(6*beta v*q*σ)*(feed v*O-signedCorrection v Y*E) ∧
    g^3*archivedZE v q y e f=(6*beta v*q^3*σ)*(quadraticMark (signedCoefficients v) Y*O-
      integratedStrictMark (signedCoefficients v) Y*E) := by
  let j : Fin 6:=⟨i.val,by have h:=i.isLt;omega⟩
  let r:=pairs j
  let c:=nodes A (F.spine.node (firstFourSite i))
  have rel : r.x=r.z*c:=valid j
  have hY : r.z-r.x=(g*r.z)*oppositeClock A g (F.spine.node (firstFourSite i)) := by
    rw [rel]
    change r.z-r.z*c=(g*r.z)*((1-c)/g)
    field_simp [ng]
  obtain ⟨eh,fh⟩:=archived_nodal_common_scale F ng pairs i valid
  exact archive_rear_brackets_scale _ _ _ _ _ _ _ _ _ _ hY live eh fh

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
