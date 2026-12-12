module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2FactoredRows
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2FactoredRows
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! A separate weight on just slot four. Every ordinary word
contains this slot exactly once in the common suffix, while
its ordinary opening and first two marks avoid it. Thus each
of the three ordinary rows scales linearly, not by [2,2,5]. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Suffix
open SmallProjectiveCubicCut ArchiveQ0 IntegralWord

variable {R : Type*} [CommRing R]

omit [CommRing R] in
def putFourth (p : Fin 6→Pair R) (q : Pair R) : Fin 6→Pair R :=
  fun j=>if j=4 then q else p j

def weightFourth (s : R) (p : Fin 6→Pair R) : Fin 6→Pair R :=
  putFourth p (archiveScalePair s (p 4))

omit [CommRing R] in
private theorem fourth_ordinary_pair (p : Fin 6→Pair R) (q : Pair R) (i : Fin 3) :
    ordinaryPair (putFourth p q) i=ordinaryPair p i := by
  fin_cases i <;> rfl

private theorem fourth_suffix_scale (s g : R) (p : Fin 6→Pair R) (T : ℕ→R) (j : ℕ) :
    readSuffix g (weightFourth s p) T j=s*readSuffix g p T j := by
  simp [readSuffix,suffixWord,weightFourth,putFourth,readTerminal,archiveScalePair]
  ring

private theorem fourth_finish_scale (s g : R) (p : Fin 6→Pair R) (T : ℕ→R) (i : Fin 3) :
    finishWord (weightFourth s p) i (readSuffix g (weightFourth s p) T)=
      s*finishWord p i (readSuffix g p T) := by
  have read : readSuffix g (weightFourth s p) T=(fun j=>s*readSuffix g p T j) :=
    funext (fourth_suffix_scale s g p T)
  rw [read]
  fin_cases i <;>
    simp [finishWord,firstMark,secondMark,twoMarks,weightFourth,putFourth] <;> ring

private theorem fourth_nodal_scale (c : Fin 3) (s η g v : R) (p : Fin 6→Pair R) (d : R) (i : Fin 3) :
    let N:=factoredNodal c η g v p d i
    factoredNodal c η g v (weightFourth s p) d i=
      ⟨s*N.main,s*N.eCorrection,s*N.oCorrection⟩ := by
  have q : weightFourth s p 5=p 5 := rfl
  have h : ordinaryPair (weightFourth s p) i=ordinaryPair p i :=
    fourth_ordinary_pair p _ i
  dsimp only
  simp only [factoredNodal,fourth_finish_scale,q,h]
  congr 1 <;> ring

theorem factored_ordinary_fourth_row_scale (c : Fin 3) (s η g v : R) (a : Fin 3→R)
    (ε : R) (p : Fin 6→Pair R) (d : R) (i k : Fin 3) :
    factoredOrdinaryRow c η g v a ε (weightFourth s p) d i k=
      s*factoredOrdinaryRow c η g v a ε p d i k := by
  let x:=ordinaryPair p i
  let q:=g*x.z
  let y:=x.z-x.x
  let N:=factoredNodal c η g v p d i
  have h : ordinaryPair (weightFourth s p) i=ordinaryPair p i :=
    fourth_ordinary_pair p _ i
  have n : factoredNodal c η g v (weightFourth s p) d i=
      ⟨s*N.main,s*N.eCorrection,s*N.oCorrection⟩ := fourth_nodal_scale c s η g v p d i
  have polys : archiveCenterBE c v q y ⟨s*N.main,s*N.eCorrection,s*N.oCorrection⟩=
      s*archiveCenterBE c v q y N ∧
      archiveCenterZE c v q y ⟨s*N.main,s*N.eCorrection,s*N.oCorrection⟩=
      s*archiveCenterZE c v q y N := by
    simpa only [one_mul,mul_one,one_pow] using scale_center_brackets c v q y s 1 N
  simp only [factoredOrdinaryRow,h,n]
  change (![archiveForwardP a x.x q*archiveCenterBE c v q y ⟨s*N.main,s*N.eCorrection,s*N.oCorrection⟩,
      ε*q*archiveCenterZE c v q y ⟨s*N.main,s*N.eCorrection,s*N.oCorrection⟩,
      ε*y*archiveCenterZE c v q y ⟨s*N.main,s*N.eCorrection,s*N.oCorrection⟩] : Fin 3→R) k=
    s*(![archiveForwardP a x.x q*archiveCenterBE c v q y N,ε*q*archiveCenterZE c v q y N,
      ε*y*archiveCenterZE c v q y N] : Fin 3→R) k
  rw [polys.1,polys.2]
  fin_cases k <;> simp <;> ring

theorem factored_ordinary_fourth_det_scale (c : Fin 3) (s η g v : R) (a : Fin 3→R)
    (ε : R) (p : Fin 6→Pair R) (d : R) :
    incidenceDet (factoredOrdinaryRow c η g v a ε (weightFourth s p) d)=
      s^3*incidenceDet (factoredOrdinaryRow c η g v a ε p d) := by
  have rows : factoredOrdinaryRow c η g v a ε (weightFourth s p) d=
      (fun (i : Fin 3) k=>s*factoredOrdinaryRow c η g v a ε p d i k) := by
    funext i k
    exact factored_ordinary_fourth_row_scale c s η g v a ε p d i k
  rw [rows,incidenceDet_row_scale]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Suffix
