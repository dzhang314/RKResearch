module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalGuard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Explicit quotient by one vertical center factor. The signed
terminal shift and the actual raw rear-pair defect give the two
nodal corrections before any polynomial division. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open SmallProjectiveCubicCut IntegralWord ArchiveQ0

variable {R : Type*} [CommRing R]

def verticalRest (c : Fin 3) (v : R) : R :=
  ![(v-1)^2*(v-2),v^3*(v-2),v^3*(v-1)^2] c

theorem rear_guard_center_split (c : Fin 3) (v : R) :
    rearGuard v=verticalFactor c v*verticalRest c v := by
  fin_cases c <;> simp [rearGuard,verticalFactor,verticalRest,mul_assoc,mul_left_comm,mul_comm]

private theorem empty_moment (g v : R) (j : ℕ) (budget : j≤5) :
    signedArchiveFlow g v [] j=moment (rearHead g v) j := by
  have h:=signed_archive_head_basis g v j (by omega)
  change signedArchiveFlow g v [] j=
    a0 g v*(mass (j+1):R)+a1 g v*(mass (j+2):R)+a2 v*(mass (j+3):R)+0*(mass (j+4):R)
  unfold a0 a1 a2
  linear_combination h

private theorem hop_moment (g v : R) (j : ℕ) (budget : j≤4) :
    signedArchiveFlow g v [none] j=moment (rearHop g v) j := by
  rw [Moment.signed_prefix_hop,empty_moment g v (j+1) (by omega),
    empty_moment g v j (by omega)]
  change a0 g v*(mass (j+2):R)+a1 g v*(mass (j+3):R)+a2 v*(mass (j+4):R)+0*(mass (j+5):R)
      -g*(a0 g v*(mass (j+1):R)+a1 g v*(mass (j+2):R)+a2 v*(mass (j+3):R)+0*(mass (j+4):R))
    =(-g*a0 g v)*(mass (j+1):R)+(a0 g v-g*a1 g v)*(mass (j+2):R)+
      (a1 g v-g*a2 v)*(mass (j+3):R)+a2 v*(mass (j+4):R)
  ring

private theorem move_mark (g v : R) (p : Pair R) (w : List (Option (Pair R))) (j : ℕ)
    (live : ∀ a∈w,∃q,a=some q) :
    signedArchiveFlow g v (some p::w) j=signedArchiveFlow g v (w++[some p]) j := by
  induction w generalizing j with
  | nil=>rfl
  | cons a w ih=>
    obtain ⟨q,rfl⟩:=live a (by simp)
    have live' : ∀a∈w,∃q,a=some q:=fun a h=>live a (List.mem_cons_of_mem _ h)
    have swap : signedArchiveFlow g v (some p::some q::w) j=
        signedArchiveFlow g v (some q::some p::w) j := by
      simp only [Moment.signed_prefix_mark]
      ring
    rw [swap]
    simp only [List.cons_append,Moment.signed_prefix_mark g v q,ih (j+1) live',ih j live']

private theorem signed_tail_delta (c : Fin 3) (g v : R) (p : Pair R)
    (w : List (Option (Pair R))) (j : ℕ) (budget : j+w.length≤4) :
    signedArchiveFlow g v (w++[some p]) j=
      -(verticalEll c)*p.z*signedArchiveFlow g v (w++[none]) j-
      verticalFactor c v*p.z*readTerminal g w (moment (verticalShiftQuot g v c)) j-
      (p.x-p.z*(1-cut g v))*signedArchiveFlow g v w j := by
  induction w generalizing j with
  | nil=>
    have bj : j≤4:=by simpa using budget
    simp only [List.nil_append,readTerminal]
    have mark : signedArchiveFlow g v [some p] j=
        p.z*signedArchiveFlow g v [some ⟨1-cut g v,1⟩] j-
          (p.x-p.z*(1-cut g v))*signedArchiveFlow g v [] j := by
      simp only [Moment.signed_prefix_mark]
      ring
    have shift : moment (rearShift g v) j=
        verticalEll c*moment (rearHop g v) j+
          verticalFactor c v*moment (verticalShiftQuot g v c) j := by
      have h : rearShift g v = (fun i => verticalEll c * rearHop g v i +
          verticalFactor c v * verticalShiftQuot g v c i) :=
        funext (rear_shift_vertical_factor g v c)
      rw [h]
      simp only [moment,dotFour]
      ring
    rw [mark,signed_cut_terminal g v j bj,shift,←hop_moment g v j bj]
    ring
  | cons a w ih=>
    have b0 : j+w.length≤4:=by simp only [List.length_cons] at budget;omega
    have b1 : j+1+w.length≤4:=by simp only [List.length_cons] at budget;omega
    have e0:=ih j b0
    have e1:=ih (j+1) b1
    cases a with
    | none=>
      simp only [List.cons_append,Moment.signed_prefix_hop,readTerminal,e0,e1]
      ring
    | some p'=>
      simp only [List.cons_append,Moment.signed_prefix_mark,readTerminal,e0,e1]
      ring

structure CenterNodal (R : Type*) where
  main : R
  eCorrection : R
  oCorrection : R

def archiveCenterNodal (c : Fin 3) (g v : R) (p : Fin 6→Pair R) (d : R)
    (i : Fin 4) : CenterNodal R :=
  let L:=archivePairWord p i
  let H:=signedArchiveFlow g v (L++[none]) 0
  ⟨(p 5).z*H,
    -(p 5).z*readTerminal g L (moment (verticalShiftQuot g v c)) 0-
      d*signedArchiveFlow g v L 0,
    -((p (archiveOpeningIndex i)).z)*d*H⟩

theorem archive_center_nodal_read (c : Fin 3) (g v : R) (p : Fin 6→Pair R) (d : R)
    (i : Fin 4) (defect : (p 5).x-(p 5).z*(1-cut g v)=verticalFactor c v*d) :
    let B:=archiveCenterNodal c g v p d i
    let x:=p (archiveOpeningIndex i)
    archiveDividedE g v p i=-(verticalEll c)*B.main+verticalFactor c v*B.eCorrection ∧
    archiveParameterO g v p i=
      ((3-v)*(g*x.z)-(x.z-x.x))*B.main+verticalFactor c v*B.oCorrection := by
  let L:=archivePairWord p i
  have len : L.length=4:=by fin_cases i <;> rfl
  have live : ∀a∈L,∃q,a=some q:=by
    intro a ha
    change a∈archivePairWord p i at ha
    simp only [archivePairWord,List.mem_map] at ha
    obtain ⟨j,_,rfl⟩:=ha
    exact ⟨_,rfl⟩
  have move:=move_mark g v (p 5) L 0 live
  have tail:=signed_tail_delta c g v (p 5) L 0
    (by simpa only [Nat.zero_add,len] using (le_rfl : 4≤4))
  have rear : (p 5).x=(p 5).z*(1-cut g v)+verticalFactor c v*d := by
    linear_combination defect
  constructor
  · simp only [archiveDividedE,archiveCenterNodal]
    rw [move,tail,defect]
    ring
  · simp only [archiveParameterO,archiveCenterNodal,rear,cut]
    ring

def archiveCenterBE (c : Fin 3) (v q y : R) (B : CenterNodal R) : R :=
  B.main*verticalBEQuot c v q y+archiveDividedBE v q y B.eCorrection B.oCorrection

def archiveCenterZE (c : Fin 3) (v q y : R) (B : CenterNodal R) : R :=
  B.main*verticalZEQuot c v q y+archiveDividedZE v q y B.eCorrection B.oCorrection

theorem archive_center_bracket_read (c : Fin 3) (v q y E O : R) (B : CenterNodal R)
    (e : E=-(verticalEll c)*B.main+verticalFactor c v*B.eCorrection)
    (o : O=((3-v)*q-y)*B.main+verticalFactor c v*B.oCorrection) :
    archiveDividedBE v q y E O=verticalFactor c v*archiveCenterBE c v q y B ∧
    archiveDividedZE v q y E O=verticalFactor c v*archiveCenterZE c v q y B := by
  rw [e,o]
  constructor
  · calc
      _=B.main*(6*archiveBeta v*archiveFeed v*((3-v)*q-y)+verticalEll c*archiveRearD v q y)+
          verticalFactor c v*archiveDividedBE v q y B.eCorrection B.oCorrection := by
        unfold archiveDividedBE
        ring
      _=_:=by rw [vertical_BE_factor,archiveCenterBE];ring
  · calc
      _=B.main*(6*archiveRearT v q y*((3-v)*q-y)+verticalEll c*archiveRearPWithoutBeta v q y)+
          verticalFactor c v*archiveDividedZE v q y B.eCorrection B.oCorrection := by
        unfold archiveDividedZE
        ring
      _=_:=by rw [vertical_ZE_factor,archiveCenterZE];ring

def archiveDividedCenterRow (c : Fin 3) (g v : R) (a : Fin 3→R) (ε : R)
    (p : Fin 6→Pair R) (rho : Pair R) (d : R) (i : Fin 4) : Fin 3→R :=
  let x:=p (archiveOpeningIndex i)
  let q:=g*x.z
  let y:=x.z-x.x
  let B:=archiveCenterNodal c g v p d i
  let be:=archiveCenterBE c v q y B
  let ze:=archiveCenterZE c v q y B
  let P:=if i=3 then archiveFifthNumerator a x.x q (p 2).x (g*(p 2).z) rho.x rho.z
    else archiveForwardP a x.x q
  let W:=if i=3 then ε*(g*(p 2).z)*rho.x else ε
  ![P*be,W*q*ze,W*y*ze]

theorem archive_divided_center_factor (c : Fin 3) (g v : R) (a : Fin 3→R) (ε : R)
    (p : Fin 6→Pair R) (rho : Pair R) (d : R) (i : Fin 4) (k : Fin 3)
    (defect : (p 5).x-(p 5).z*(1-cut g v)=verticalFactor c v*d) :
    archiveDividedRow g v a ε p rho i k=
      verticalFactor c v*archiveDividedCenterRow c g v a ε p rho d i k := by
  obtain ⟨e,o⟩:=archive_center_nodal_read c g v p d i defect
  let x:=p (archiveOpeningIndex i)
  obtain ⟨be,ze⟩:=archive_center_bracket_read c v (g*x.z) (x.z-x.x)
    (archiveDividedE g v p i) (archiveParameterO g v p i) (archiveCenterNodal c g v p d i) e o
  dsimp only [x] at be ze
  fin_cases k
  · by_cases hi : i = 3
    · subst i
      simp [archiveDividedRow,archiveDividedCenterRow,be] <;> ring
    · simp [archiveDividedRow,archiveDividedCenterRow,hi,be] <;> ring
  · by_cases hi : i = 3
    · subst i
      simp [archiveDividedRow,archiveDividedCenterRow,ze] <;> ring
    · simp [archiveDividedRow,archiveDividedCenterRow,hi,ze] <;> ring
  · by_cases hi : i = 3
    · subst i
      simp [archiveDividedRow,archiveDividedCenterRow,ze] <;> ring
    · simp [archiveDividedRow,archiveDividedCenterRow,hi,ze] <;> ring

def archiveRawCenterRow (c : Fin 3) (g u v : R) (i : Fin 4) : Fin 3→R :=
  archiveDividedCenterRow c g v (archiveCleanForwardNumerator u) (2+4*u)
    (archiveRawReducedDeck g u v) (archiveRawReducedRho g u v)
    (-g*verticalRest c v*archiveRawNormalizedR g u v 2) i

theorem archive_raw_center_factor (c : Fin 3) (g u v : R) (i : Fin 4) (k : Fin 3) :
    archiveRawDividedRow g u v i k=verticalFactor c v*archiveRawCenterRow c g u v i k := by
  unfold archiveRawDividedRow archiveRawCenterRow
  apply archive_divided_center_factor
  rw [raw_rear_pair_defect g u v,rear_guard_center_split c v]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
