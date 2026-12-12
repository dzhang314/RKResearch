module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2Suffix
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRowScaling
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Two ring-level normalizations of the three ordinary archive rows.
The rear marks carry independent scales, and the row/column factors
between the parameter and divided rows are literal. No coordinate
is cancelled. No fourth row or determinant expansion enters. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open SmallProjectiveCubicCut
open VerticalCenter2Suffix (omitThree firstMark secondMark archive_word_shared_suffix suffixWord ordinaryPair)

variable {R : Type*} [CommRing R]

def rearSlotWeights (s t : R) : Fin 6→R := ![1,1,1,s,t,1]

def rearScaledDeck (s t : R) (p : Fin 6→Pair R) : Fin 6→Pair R :=
  fun j=>archiveScalePair (rearSlotWeights s t j) (p j)

private theorem omit_ne_fourth (i : Fin 3) : omitThree i≠3 := by
  fin_cases i <;> decide

private theorem rear_scale_opening (s t : R) (p : Fin 6→Pair R) (i : Fin 3) :
    rearScaledDeck s t p (archiveOpeningIndex (omitThree i))=
      p (archiveOpeningIndex (omitThree i)) := by
  fin_cases i <;> simp [rearScaledDeck,rearSlotWeights,omitThree,archiveOpeningIndex,archiveScalePair]

private theorem rear_scale_five (s t : R) (p : Fin 6→Pair R) :
    rearScaledDeck s t p 5=p 5 := by
  simp [rearScaledDeck,rearSlotWeights,archiveScalePair]

private theorem rear_scaled_signed_words (g v s t : R) (p : Fin 6→Pair R) (i : Fin 3) :
    let P:=rearScaledDeck s t p
    signedArchiveFlow g v (some (P 5)::archivePairWord P (omitThree i)) 0=
      (s*t)*signedArchiveFlow g v (some (p 5)::archivePairWord p (omitThree i)) 0 ∧
    signedArchiveFlow g v (archivePairWord P (omitThree i)++[none]) 0=
      (s*t)*signedArchiveFlow g v (archivePairWord p (omitThree i)++[none]) 0 := by
  let P:=rearScaledDeck s t p
  let w:=rearSlotWeights s t
  let ids : List (Fin 6):=[firstMark i,secondMark i,3,4]
  have repr (a : Fin 6→Pair R) : archivePairWord a (omitThree i)=
      ids.map (fun j=>some (a j)) := by
    simpa only [ids,List.map_cons,List.map_nil,suffixWord] using archive_word_shared_suffix a i
  have prod : (ids.map w).prod=s*t := by
    fin_cases i <;> simp [ids,w,firstMark,secondMark,rearSlotWeights]
  have w5 : w 5=1 := by
    simp [w,rearSlotWeights]
  have prodE : ((5::ids).map w).prod=s*t := by
    rw [List.map_cons,List.prod_cons,w5,one_mul,prod]
  have hE:=archive_signed_flow_scale_prefix g v (5::ids) [] p w 0
  rw [prodE] at hE
  simp only [List.append_nil] at hE
  change signedArchiveFlow g v (some (P 5)::ids.map (fun j=>some (P j))) 0=
    (s*t)*signedArchiveFlow g v (some (p 5)::ids.map (fun j=>some (p j))) 0 at hE
  have hO:=archive_signed_flow_scale_prefix g v ids [none] p w 0
  rw [prod] at hO
  change signedArchiveFlow g v ((ids.map (fun j=>some (P j)))++[none]) 0=
    (s*t)*signedArchiveFlow g v ((ids.map (fun j=>some (p j)))++[none]) 0 at hO
  exact ⟨by simpa only [←repr] using hE,by simpa only [←repr] using hO⟩

theorem ordinary_parameter_rear_slots_scale (g v s t : R) (a : Fin 3→R) (ε : R)
    (p : Fin 6→Pair R) (rho rho' : Pair R) (i : Fin 3) :
    archiveParameterRow g v a ε (rearScaledDeck s t p) rho' (omitThree i)=
      fun k=>(s*t)*archiveParameterRow g v a ε p rho (omitThree i) k := by
  let P:=rearScaledDeck s t p
  have opening : P (archiveOpeningIndex (omitThree i))=p (archiveOpeningIndex (omitThree i)) :=
    rear_scale_opening s t p i
  have fifth : P 5=p 5 := rear_scale_five s t p
  obtain ⟨hwE,hwO⟩:=rear_scaled_signed_words g v s t p i
  change signedArchiveFlow g v (some (P 5)::archivePairWord P (omitThree i)) 0=_
    at hwE
  change signedArchiveFlow g v (archivePairWord P (omitThree i)++[none]) 0=_
    at hwO
  have e : archiveParameterE g v P (omitThree i)=(s*t)*archiveParameterE g v p (omitThree i) := by
    unfold archiveParameterE
    rw [opening,hwE]
    ring
  have o : archiveParameterO g v P (omitThree i)=(s*t)*archiveParameterO g v p (omitThree i) := by
    unfold archiveParameterO
    rw [opening,fifth,hwO]
    ring
  change archiveParameterRow g v a ε P rho' (omitThree i)=_
  funext k
  fin_cases k <;> simp only [archiveParameterRow,opening,e,o,if_neg (omit_ne_fourth i)]
  all_goals simp [archivedBE,archivedZE] <;> ring

theorem ordinary_parameter_to_divided (g v : R) (a : Fin 3→R) (ε : R)
    (p : Fin 6→Pair R) (rho : Pair R) (i : Fin 3) :
    archiveParameterRow g v a ε p rho (omitThree i)=
      fun k=>(g*(ordinaryPair p i).z)*
        (archiveDividedColumnScale v k*archiveDividedRow g v a ε p rho (omitThree i) k) := by
  funext k
  fin_cases k <;> simp [archiveParameterRow,archiveDividedRow,archiveParameterE,archiveDividedE,
    archiveDividedColumnScale,archivedBE,archiveDividedBE,archivedZE,archiveDividedZE,
    archive_rear_P_beta,omit_ne_fourth i,ordinaryPair] <;> ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
