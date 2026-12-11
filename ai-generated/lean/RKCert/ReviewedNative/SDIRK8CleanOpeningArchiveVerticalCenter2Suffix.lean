module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenterRead
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Shared two-mark suffix for the three ordinary center rows.
Their omitted-row-3 minor uses six bracket quantities and three
plain clock wedges. Nothing here is specialized modulo a prime. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Suffix
open SmallProjectiveCubicCut ArchiveQ0

variable {R : Type*} [CommRing R]

def omitThree (i : Fin 3) : Fin 4 := ⟨i.val,lt_trans i.isLt (by decide : 3<4)⟩

theorem omit_three_eq : omitThree=(3:Fin 4).succAbove := by
  funext i
  fin_cases i <;> rfl

private theorem omit_three_ne (i : Fin 3) : omitThree i≠3 := by
  intro h
  have e:=congrArg Fin.val h
  change i.val=3 at e
  have lt:=i.isLt
  omega

def firstMark (i : Fin 3) : Fin 6 := ![1,0,0] i
def secondMark (i : Fin 3) : Fin 6 := ![2,2,1] i

def suffixWord (p : Fin 6→Pair R) : List (Option (Pair R)) :=
  [some (p 3),some (p 4)]

omit [CommRing R] in
theorem archive_word_shared_suffix (p : Fin 6→Pair R) (i : Fin 3) :
    archivePairWord p (omitThree i)=some (p (firstMark i))::some (p (secondMark i))::suffixWord p := by
  fin_cases i <;> rfl

def twoMarks (a b : Pair R) (T : ℕ→R) : R :=
  2*a.z*b.z*T 2-(a.z*b.x+a.x*b.z)*T 1+a.x*b.x*T 0

theorem read_two_marks (g : R) (a b : Pair R) (w : List (Option (Pair R))) (t : ℕ→R) :
    readTerminal g (some a::some b::w) t 0=twoMarks a b (readTerminal g w t) := by
  simp [readTerminal,twoMarks]
  ring

theorem signed_append_terminal (g v : R) (w tail : List (Option (Pair R))) (j : ℕ) :
    signedArchiveFlow g v (w++tail) j=readTerminal g w (signedArchiveFlow g v tail) j := by
  induction w generalizing j with
  | nil=>rfl
  | cons q w ih=>
    cases q with
    | none=>simp only [List.cons_append,Moment.signed_prefix_hop,readTerminal,ih]
    | some q=>simp only [List.cons_append,Moment.signed_prefix_mark,readTerminal,ih]

def ordinaryPair (p : Fin 6→Pair R) (i : Fin 3) : Pair R :=
  p (archiveOpeningIndex (omitThree i))

def readSuffix (g : R) (p : Fin 6→Pair R) (t : ℕ→R) : ℕ→R :=
  readTerminal g (suffixWord p) t

def finishWord (p : Fin 6→Pair R) (i : Fin 3) (T : ℕ→R) : R :=
  twoMarks (p (firstMark i)) (p (secondMark i)) T

theorem ordinary_nodal_suffix (c : Fin 3) (g v : R) (p : Fin 6→Pair R) (d : R) (i : Fin 3) :
    archiveCenterNodal c g v p d (omitThree i)=
      let H:=finishWord p i (readSuffix g p (signedArchiveFlow g v [none]))
      let E:=finishWord p i (readSuffix g p (signedArchiveFlow g v []))
      let J:=finishWord p i (readSuffix g p (moment (verticalShiftQuot g v c)))
      ⟨(p 5).z*H,-(p 5).z*J-d*E,-(ordinaryPair p i).z*d*H⟩ := by
  have tr (t : ℕ→R) : readTerminal g (archivePairWord p (omitThree i)) t 0=
      finishWord p i (readSuffix g p t) := by
    rw [archive_word_shared_suffix]
    exact read_two_marks g _ _ _ t
  have h : signedArchiveFlow g v (archivePairWord p (omitThree i)++[none]) 0=
      finishWord p i (readSuffix g p (signedArchiveFlow g v [none])) := by
    rw [signed_append_terminal,tr]
  have e : signedArchiveFlow g v (archivePairWord p (omitThree i)) 0=
      finishWord p i (readSuffix g p (signedArchiveFlow g v [])) := by
    have z:=signed_append_terminal g v (archivePairWord p (omitThree i)) [] 0
    rw [List.append_nil,tr] at z
    exact z
  simp only [archiveCenterNodal,h,e,tr,ordinaryPair]

def ordinaryA (c : Fin 3) (g v : R) (a : Fin 3→R) (p : Fin 6→Pair R) (d : R) (i : Fin 3) : R :=
  let x:=ordinaryPair p i
  archiveForwardP a x.x (g*x.z)*
    archiveCenterBE c v (g*x.z) (x.z-x.x) (archiveCenterNodal c g v p d (omitThree i))

def ordinaryZ (c : Fin 3) (g v : R) (p : Fin 6→Pair R) (d : R) (i : Fin 3) : R :=
  let x:=ordinaryPair p i
  archiveCenterZE c v (g*x.z) (x.z-x.x) (archiveCenterNodal c g v p d (omitThree i))

theorem ordinary_center_row (c : Fin 3) (g v : R) (a : Fin 3→R) (ε : R)
    (p : Fin 6→Pair R) (rho : Pair R) (d : R) (i : Fin 3) :
    archiveDividedCenterRow c g v a ε p rho d (omitThree i)=
      let x:=ordinaryPair p i
      ![ordinaryA c g v a p d i,ε*(g*x.z)*ordinaryZ c g v p d i,
        ε*(x.z-x.x)*ordinaryZ c g v p d i] := by
  simp [archiveDividedCenterRow,ordinaryA,ordinaryZ,ordinaryPair,omit_three_ne i]

def clockWedge (x y : Pair R) : R := x.x*y.z-x.z*y.x

def ordinaryDet (ε g : R) (A Z : Fin 3→R) (P : Fin 3→Pair R) : R :=
  ε^2*g*(A 0*Z 1*Z 2*clockWedge (P 1) (P 2)-
    A 1*Z 0*Z 2*clockWedge (P 0) (P 2)+A 2*Z 0*Z 1*clockWedge (P 0) (P 1))

theorem ordinary_det_factor (ε g : R) (A Z : Fin 3→R) (P : Fin 3→Pair R) :
    incidenceDet (fun i=>![A i,ε*(g*(P i).z)*Z i,ε*((P i).z-(P i).x)*Z i])=
      ordinaryDet ε g A Z P := by
  simp [incidenceDet,ordinaryDet,clockWedge]
  ring

theorem actual_omit_three_factor (c : Fin 3) (g u v : R) :
    archiveCenterMinor c g u v ((3:Fin 4).succAbove)=
      let p:=archiveRawReducedDeck g u v
      let d:=-g*verticalRest c v*archiveRawNormalizedR g u v 2
      ordinaryDet (2+4*u) g (ordinaryA c g v (archiveCleanForwardNumerator u) p d)
        (ordinaryZ c g v p d) (ordinaryPair p) := by
  rw [←omit_three_eq]
  unfold archiveCenterMinor archiveRawCenterRow
  simp only [ordinary_center_row,ordinary_det_factor]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Suffix
