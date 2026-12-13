module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveCofactorScaling
import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveCells
import RKCert.ReviewedNative.SDIRK8ReciprocalMomentWord
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Only the constant diagonal face of the two ordinary middle
marks. The signed rows are still stock; no time tape is read. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open SmallProjectiveCubicCut
open RegularClock GradedPathHeight.MiddlePencil
open IntegralWord (mass affine)

variable {R : Type*} [CommRing R]

def quadraticI3FaceScale (u v : R) : R :=
  (2*(u-1)^2*(u-2))*(2*(v-1)^2*(v-2))

def quadraticI3FaceWord : Fin 3→List (Option R) :=
  ![[],[some 0],[none]]

def quadraticI3FaceTop : Fin 3→R := ![8,4,1]
def quadraticI3FaceSide : Fin 3→R := ![24,12,3]

private theorem i3_zero_head (v : R) (j : ℕ) (bound : j+2≤7) :
    signedArchiveFlow 0 v [] j=2*(v-1)^2*(v-2)*(mass (j+3):R) := by
  simpa only [zero_pow (by decide : (2:ℕ)≠0),zero_mul,mul_zero,sub_zero,zero_add] using
    signed_archive_head_basis (0:R) v j bound

theorem quadratic_I3_zero_face_cells (u v : R) (k : Fin 3) :
    let w:=quadraticI3FaceWord (R:=R) k
    let s:=quadraticI3FaceScale u v
    archiveCells 0 u v w 0 0=s*quadraticI3FaceTop k ∧
    archiveCells 0 u v w 1 0=s*quadraticI3FaceSide k ∧
    archiveCells 0 u v w 0 1=s*quadraticI3FaceSide k := by
  have m6 : mass 6=56 := by decide
  have m7 : mass 7=8 := by decide
  have m8 : mass 8=1 := by decide
  have h3:=i3_zero_head v 3 (by decide)
  have h4:=i3_zero_head v 4 (by decide)
  have h5:=i3_zero_head v 5 (by decide)
  fin_cases k <;> refine ⟨?_,?_,?_⟩
  all_goals norm_num [quadraticI3FaceWord,quadraticI3FaceScale,quadraticI3FaceTop,quadraticI3FaceSide,
    archiveCells,reflected,archiveRawCells,archiveClockSlot,affine,balanced_archive_divided_head,
    Moment.signed_prefix_hop,Moment.signed_prefix_mark,h3,h4,h5,m6,m7,m8] <;> ring

private theorem i3_zero_face_table (u v : R) (q : Fin 4→R) (h1 : q 1=0) (h2 : q 2=0) (k : Fin 3) :
    let w:=quadraticI3FaceWord (R:=R) k
    let s:=quadraticI3FaceScale u v
    archiveCofactorTable 0 u v q w false false=s*quadraticI3FaceTop k ∧
    archiveCofactorTable 0 u v q w true false=q 0*(s*quadraticI3FaceSide k) ∧
    archiveCofactorTable 0 u v q w false true=q 0*(s*quadraticI3FaceSide k) := by
  obtain ⟨top,left,right⟩:=quadratic_I3_zero_face_cells u v k
  refine ⟨top,?_,?_⟩
  · simp only [archiveCofactorTable,archivePairedShift,h2,zero_mul,sub_zero,left]
  · simp only [archiveCofactorTable,archivePairedShift,h1,zero_mul,sub_zero,right]

theorem quadratic_I3_zero_face_middle (u v : R) (q : Fin 4→R) (h1 : q 1=0) (h2 : q 2=0)
    (front : Bool) : archiveCofactorMiddle 0 u v q front=(⟨0,0⟩:Pair R) := by
  let s:=quadraticI3FaceScale u v
  have hm : archiveCofactorTable 0 u v q [] false false=s*8 ∧
      archiveCofactorTable 0 u v q [] true false=q 0*(s*24) ∧
      archiveCofactorTable 0 u v q [] false true=q 0*(s*24) :=
    i3_zero_face_table u v q h1 h2 0
  have hc : archiveCofactorTable 0 u v q [some 0] false false=s*4 ∧
      archiveCofactorTable 0 u v q [some 0] true false=q 0*(s*12) ∧
      archiveCofactorTable 0 u v q [some 0] false true=q 0*(s*12) :=
    i3_zero_face_table u v q h1 h2 1
  have ht : archiveCofactorTable 0 u v q [none] false false=s*1 ∧
      archiveCofactorTable 0 u v q [none] true false=q 0*(s*3) ∧
      archiveCofactorTable 0 u v q [none] false true=q 0*(s*3) :=
    i3_zero_face_table u v q h1 h2 2
  cases front
  · change (⟨colCross (archiveCofactorTable 0 u v q [none]) (archiveCofactorTable 0 u v q [some 0]),
      colCross (archiveCofactorTable 0 u v q [none]) (archiveCofactorTable 0 u v q [])⟩:Pair R)=_
    simp only [colCross,hm.1,hm.2.2,hc.1,hc.2.2,ht.1,ht.2.2]
    congr 1 <;> ring
  · change (⟨rowCross (archiveCofactorTable 0 u v q [none]) (archiveCofactorTable 0 u v q [some 0]),
      rowCross (archiveCofactorTable 0 u v q [none]) (archiveCofactorTable 0 u v q [])⟩:Pair R)=_
    simp only [rowCross,hm.1,hm.2.1,hc.1,hc.2.1,ht.1,ht.2.1]
    congr 1 <;> ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
