module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2Suffix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! A structural factor of the three necessary ordinary rows.
The sole input is that pairs 2,4,5 have a common factor eta.
No cofactor arithmetic, jet coefficients, or field division enters. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Suffix
open SmallProjectiveCubicCut ArchiveQ0 IntegralWord

def markOrder (j : Fin 6) : ℕ := ![0,0,1,0,1,1] j

def wordOrder (i : Fin 3) : ℕ :=
  markOrder (firstMark i)+markOrder (secondMark i)+1

def openingOrder (i : Fin 3) : ℕ := markOrder (archiveOpeningIndex (omitThree i))

theorem factor_row_orders (i : Fin 3) : wordOrder i+openingOrder i*4=(![2,2,5]:Fin 3→ℕ) i := by
  fin_cases i <;> decide

variable {R : Type*} [CommRing R]

def rescaleDeck (η : R) (p : Fin 6→Pair R) (j : Fin 6) : Pair R :=
  archiveScalePair (η^markOrder j) (p j)

private theorem rescale_five (η : R) (p : Fin 6→Pair R) :
    rescaleDeck η p 5=archiveScalePair η (p 5) := by
  rw [rescaleDeck,show markOrder (5:Fin 6)=1 by decide,pow_one]

private theorem rescale_ordinary_pair (η : R) (p : Fin 6→Pair R) (i : Fin 3) :
    ordinaryPair (rescaleDeck η p) i=archiveScalePair (η^openingOrder i) (ordinaryPair p i) :=
  rfl

private theorem rescale_suffix (η g : R) (p : Fin 6→Pair R) (T : ℕ→R) (j : ℕ) :
    readSuffix g (rescaleDeck η p) T j=η*readSuffix g p T j := by
  have j₃ : markOrder (3:Fin 6)=0 := by decide
  have j₄ : markOrder (4:Fin 6)=1 := by decide
  simp only [readSuffix,suffixWord,rescaleDeck,j₃,j₄,pow_zero,pow_one,
    readTerminal,archiveScalePair]
  ring

private theorem scale_two_marks (s t w : R) (p q : Pair R) (T : ℕ→R) :
    twoMarks (archiveScalePair s p) (archiveScalePair t q) (fun j=>w*T j)=
      (s*t*w)*twoMarks p q T := by
  simp only [twoMarks,archiveScalePair]
  ring

theorem rescale_ordinary_word (η g : R) (p : Fin 6→Pair R) (T : ℕ→R) (i : Fin 3) :
    finishWord (rescaleDeck η p) i (readSuffix g (rescaleDeck η p) T)=
      η^wordOrder i*finishWord p i (readSuffix g p T) := by
  have tail : readSuffix g (rescaleDeck η p) T=(fun j=>η*readSuffix g p T j) :=
    funext (rescale_suffix η g p T)
  change twoMarks
    (archiveScalePair (η^markOrder (firstMark i)) (p (firstMark i)))
    (archiveScalePair (η^markOrder (secondMark i)) (p (secondMark i)))
    (readSuffix g (rescaleDeck η p) T)=_
  rw [tail,scale_two_marks,wordOrder,pow_succ,pow_add,finishWord]

def factoredNodal (c : Fin 3) (η g v : R) (p : Fin 6→Pair R) (d : R) (i : Fin 3) :
    CenterNodal R :=
  let H:=finishWord p i (readSuffix g p (signedArchiveFlow g v [none]))
  let F:=finishWord p i (readSuffix g p (signedArchiveFlow g v []))
  let J:=finishWord p i (readSuffix g p (moment (verticalShiftQuot g v c)))
  ⟨η*(p 5).z*H,-(η*(p 5).z)*J-d*F,-(ordinaryPair p i).z*d*H⟩

private theorem rescale_ordinary_nodal (c : Fin 3) (η g v : R) (p : Fin 6→Pair R)
    (d : R) (i : Fin 3) :
    let N:=factoredNodal c η g v p d i
    let w:=η^wordOrder i
    let s:=η^openingOrder i
    archiveCenterNodal c g v (rescaleDeck η p) d (omitThree i)=
      ⟨w*N.main,w*N.eCorrection,(w*s)*N.oCorrection⟩ := by
  dsimp only
  rw [ordinary_nodal_suffix]
  simp only [rescale_ordinary_word,rescale_ordinary_pair,rescale_five,archiveScalePair,
    factoredNodal]
  congr 1 <;> ring

private theorem scale_center_brackets (c : Fin 3) (v q y w s : R) (N : CenterNodal R) :
    let M : CenterNodal R:=⟨w*N.main,w*N.eCorrection,(w*s)*N.oCorrection⟩
    archiveCenterBE c v (s*q) (s*y) M=(w*s)*archiveCenterBE c v q y N ∧
    archiveCenterZE c v (s*q) (s*y) M=(w*s^3)*archiveCenterZE c v q y N := by
  dsimp only
  constructor
  · fin_cases c <;> (simp [archiveCenterBE,verticalBEQuot,archiveDividedBE,archiveRearD];ring)
  · fin_cases c <;> (simp [archiveCenterZE,verticalZEQuot,archiveDividedZE,archiveRearT,
      archiveRearPWithoutBeta];ring)

private theorem scale_forward_pair (a : Fin 3→R) (s g : R) (p : Pair R) :
    archiveForwardP a (archiveScalePair s p).x (s*(g*p.z))=
      s^3*archiveForwardP a p.x (g*p.z) := by
  simp only [archiveForwardP,archiveScalePair]
  ring

def factoredOrdinaryRow (c : Fin 3) (η g v : R) (a : Fin 3→R) (ε : R)
    (p : Fin 6→Pair R) (d : R) (i : Fin 3) : Fin 3→R :=
  let x:=ordinaryPair p i
  let q:=g*x.z
  let y:=x.z-x.x
  let N:=factoredNodal c η g v p d i
  let be:=archiveCenterBE c v q y N
  let ze:=archiveCenterZE c v q y N
  ![archiveForwardP a x.x q*be,ε*q*ze,ε*y*ze]

theorem factor_ordinary_row (c : Fin 3) (η g v : R) (a : Fin 3→R) (ε : R)
    (p : Fin 6→Pair R) (rho : Pair R) (d : R) (i : Fin 3) (k : Fin 3) :
    archiveDividedCenterRow c g v a ε (rescaleDeck η p) rho d (omitThree i) k=
      η^(wordOrder i+openingOrder i*4)*factoredOrdinaryRow c η g v a ε p d i k := by
  let x:=ordinaryPair p i
  let q:=g*x.z
  let y:=x.z-x.x
  let w:=η^wordOrder i
  let s:=η^openingOrder i
  let N:=factoredNodal c η g v p d i
  have xp : ordinaryPair (rescaleDeck η p) i=archiveScalePair s x :=
    rescale_ordinary_pair η p i
  have qh : g*(archiveScalePair s x).z=s*q := by
    simp only [archiveScalePair,q]
    ring
  have yh : (archiveScalePair s x).z-(archiveScalePair s x).x=s*y := by
    simp only [archiveScalePair,y]
    ring
  have nh : archiveCenterNodal c g v (rescaleDeck η p) d (omitThree i)=
      ⟨w*N.main,w*N.eCorrection,(w*s)*N.oCorrection⟩ :=
    rescale_ordinary_nodal c η g v p d i
  obtain ⟨be,ze⟩:=scale_center_brackets c v q y w s N
  have scale : η^(wordOrder i+openingOrder i*4)=w*s^4 := by
    simp only [pow_add,pow_mul,w,s]
  have forward : archiveForwardP a (archiveScalePair s x).x (s*q)=
      s^3*archiveForwardP a x.x q := scale_forward_pair a s g x
  rw [ordinary_center_row,scale]
  simp only [ordinaryA,ordinaryZ,xp]
  simp only [qh,yh,nh,be,ze,forward]
  fin_cases k <;> (simp [factoredOrdinaryRow,x,q,y,N];ring)

theorem factor_ordinary_det (c : Fin 3) (η g v : R) (a : Fin 3→R) (ε : R)
    (p : Fin 6→Pair R) (rho : Pair R) (d : R) :
    incidenceDet (fun i=>archiveDividedCenterRow c g v a ε (rescaleDeck η p) rho d (omitThree i))=
      η^9*incidenceDet (factoredOrdinaryRow c η g v a ε p d) := by
  have rows : (fun i=>archiveDividedCenterRow c g v a ε (rescaleDeck η p) rho d (omitThree i))=
      (fun (i : Fin 3) k=>η^(wordOrder i+openingOrder i*4)*factoredOrdinaryRow c η g v a ε p d i k) := by
    funext i k
    exact factor_ordinary_row c η g v a ε p rho d i k
  rw [rows,incidenceDet_row_scale]
  simp only [factor_row_orders]
  change ((η^2*η^2)*η^5)*incidenceDet (factoredOrdinaryRow c η g v a ε p d)=_
  ring

/-- Actual center minor: the scaled deck is explicit and must be paid
at the call site. The exterior / physical V-2 factor is not cancelled. -/
theorem factor_actual_center_two (η g u v : R) (p : Fin 6→Pair R)
    (deck : archiveRawReducedDeck g u v=rescaleDeck η p) :
    archiveCenterMinor 2 g u v ((3:Fin 4).succAbove)=
      η^9*incidenceDet (factoredOrdinaryRow 2 η g v (archiveCleanForwardNumerator u)
        (2+4*u) p (-g*verticalRest 2 v*archiveRawNormalizedR g u v 2)) := by
  rw [←omit_three_eq]
  simp only [archiveCenterMinor,archiveRawCenterRow,deck]
  exact factor_ordinary_det 2 η g v _ _ p (archiveRawReducedRho g u v) _

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Suffix
