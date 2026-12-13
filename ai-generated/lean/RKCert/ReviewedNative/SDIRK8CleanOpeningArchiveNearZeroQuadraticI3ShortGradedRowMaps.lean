module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortRearSignedScale
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveWordMap
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Map the same three ordinary graded rows over one ring hom.
Only four deck positions are observed once the suffix is supplied. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open SmallProjectiveCubicCut
open VerticalCenter2Suffix (ordinaryPair firstMark secondMark)

variable {R U : Type*} [CommRing R] [CommRing U]

private theorem i3_suffix_head_map (f : R→+*U) (S : Fin 3→R) (T : ℕ→R) (j : ℕ) :
    f (quadraticI3SuffixHead S T j)=quadraticI3SuffixHead (fun i=>f (S i)) (fun k=>f (T k)) j := by
  simp [quadraticI3SuffixHead,map_ofNat]

private theorem i3_finish_opening_map (f : R→+*U) (a b : Pair R) (T : ℕ→R) (j : ℕ) :
    f (quadraticI3FinishOpeningsAt a b T j)=
      quadraticI3FinishOpeningsAt (archiveMapPair f a) (archiveMapPair f b) (fun k=>f (T k)) j := by
  simp [quadraticI3FinishOpeningsAt,archiveMapPair,map_ofNat]

private theorem i3_ordinary_eo_map (f : R→+*U) (g : R) (p : Fin 6→Pair R) (S : Fin 3→R)
    (T : ℕ→R) (i : Fin 3) :
    f (quadraticI3SharedE p S T i)=
      quadraticI3SharedE (fun k=>archiveMapPair f (p k)) (fun k=>f (S k)) (fun k=>f (T k)) i ∧
    f (quadraticI3SharedO g p S T i)=
      quadraticI3SharedO (f g) (fun k=>archiveMapPair f (p k)) (fun k=>f (S k)) (fun k=>f (T k)) i := by
  have hT : (fun j=>f (quadraticI3SuffixHead S T j))=
      quadraticI3SuffixHead (fun i=>f (S i)) (fun k=>f (T k)) :=
    funext (i3_suffix_head_map f S T)
  have hop : (fun j=>f (T (j+1)-g*T j))=(fun j=>f (T (j+1))-f g*f (T j)) := by
    funext j
    simp only [map_sub,map_mul]
  have hH : (fun j=>f (quadraticI3SuffixHead S (fun k=>T (k+1)-g*T k) j))=
      quadraticI3SuffixHead (fun i=>f (S i)) (fun j=>f (T (j+1))-f g*f (T j)) := by
    funext j
    rw [i3_suffix_head_map,hop]
  constructor
  · simp only [quadraticI3SharedE,map_sub,map_mul,i3_finish_opening_map,hT,archiveMapPair]
  · simp only [quadraticI3SharedO,map_sub,map_mul,i3_finish_opening_map,hH,ordinaryPair,archiveMapPair]

private theorem i3_graded_terminal_map (f : R→+*U) (g d : R) (p : Fin 6→R) (j : ℕ) :
    f (quadraticI3GradedTerminalHead g d p j)=
      quadraticI3GradedTerminalHead (f g) (f d) (fun k=>f (p k)) j := by
  simp [quadraticI3GradedTerminalHead,quadraticI3GradedRearCubic,quadraticScaledHeadA,
    quadraticScaledHeadB,quadraticScaledHeadHalfC,map_ofNat]

private theorem i3_graded_be_map (f : R→+*U) (d : R) (p : Fin 6→R) (q y E O : R) :
    f (quadraticI3GradedBE d p q y E O)=
      quadraticI3GradedBE (f d) (fun k=>f (p k)) (f q) (f y) (f E) (f O) := by
  simp [quadraticI3GradedBE,quadraticI3GradedRearQuintic,quadraticI3RearQuinticTerms,map_ofNat]

private theorem i3_graded_ze_map (f : R→+*U) (d : R) (p : Fin 6→R) (q y E O : R) :
    f (quadraticI3GradedZE d p q y E O)=
      quadraticI3GradedZE (f d) (fun k=>f (p k)) (f q) (f y) (f E) (f O) := by
  simp [quadraticI3GradedZE,quadraticI3GradedRearCubic,quadraticScaledHeadA,quadraticScaledHeadB,
    quadraticScaledHeadHalfC,map_ofNat]

theorem quadratic_I3_graded_ordinary_row_map (f : R→+*U) (g d : R) (a : Fin 3→R)
    (deck : Fin 6→Pair R) (n S : Fin 3→R) (p : Fin 6→R) (i : Fin 3) :
    f (quadraticI3GradedShortA g d a deck n S p i)=quadraticI3GradedShortA (f g) (f d)
      (fun k=>f (a k)) (fun k=>archiveMapPair f (deck k)) (fun k=>f (n k)) (fun k=>f (S k))
      (fun k=>f (p k)) i ∧
    f (quadraticI3GradedShortZ g d deck S p i)=quadraticI3GradedShortZ (f g) (f d)
      (fun k=>archiveMapPair f (deck k)) (fun k=>f (S k)) (fun k=>f (p k)) i := by
  have hT : (fun j=>f (quadraticI3GradedTerminalHead g d p j))=
      quadraticI3GradedTerminalHead (f g) (f d) (fun k=>f (p k)) :=
    funext (i3_graded_terminal_map f g d p)
  obtain ⟨hE,hO⟩:=i3_ordinary_eo_map f g deck S (quadraticI3GradedTerminalHead g d p) i
  constructor
  · simp only [quadraticI3GradedShortA,map_mul,i3_graded_be_map,hE,hO,hT,ordinaryPair,archiveMapPair,
      archiveForwardP,map_add,map_sub,map_neg,map_pow,map_ofNat]
  · simp only [quadraticI3GradedShortZ,i3_graded_ze_map,hE,hO,hT,map_mul,map_sub,ordinaryPair,archiveMapPair]

omit [CommRing R] in
private theorem i3_ordinary_opening_support (p q : Fin 6→Pair R)
    (h0 : p 0=q 0) (h1 : p 1=q 1) (h2 : p 2=q 2) (i : Fin 3) :
    ordinaryPair p i=ordinaryPair q i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem quadratic_I3_graded_ordinary_row_support (g d : R) (a : Fin 3→R)
    (p q : Fin 6→Pair R) (n S : Fin 3→R) (V : Fin 6→R)
    (h0 : p 0=q 0) (h1 : p 1=q 1) (h2 : p 2=q 2) (h5 : p 5=q 5) (i : Fin 3) :
    quadraticI3GradedShortA g d a p n S V i=quadraticI3GradedShortA g d a q n S V i ∧
      quadraticI3GradedShortZ g d p S V i=quadraticI3GradedShortZ g d q S V i := by
  have left : p (firstMark i)=q (firstMark i) := by
    fin_cases i
    · exact h1
    · exact h0
    · exact h0
  have right : p (secondMark i)=q (secondMark i) := by
    fin_cases i
    · exact h2
    · exact h2
    · exact h1
  have x:=i3_ordinary_opening_support p q h0 h1 h2 i
  have E (T : ℕ→R) : quadraticI3SharedE p S T i=quadraticI3SharedE q S T i := by
    simp only [quadraticI3SharedE,h5,left,right]
  have O (T : ℕ→R) : quadraticI3SharedO g p S T i=quadraticI3SharedO g q S T i := by
    simp only [quadraticI3SharedO,h5,left,right,x]
  constructor
  · simp only [quadraticI3GradedShortA,x,E,O]
  · simp only [quadraticI3GradedShortZ,x,E,O]

theorem quadratic_I3_short_wedge_map (f : R→+*U) (p : Fin 6→Pair R) (n : Fin 3→R) (i j : Fin 3) :
    f (quadraticI3ShortWedge p n i j)=
      quadraticI3ShortWedge (fun k=>archiveMapPair f (p k)) (fun k=>f (n k)) i j := by
  simp only [quadraticI3ShortWedge,ordinaryPair,archiveMapPair,map_mul,map_sub]

theorem quadratic_I3_short_wedge_support (p q : Fin 6→Pair R) (n : Fin 3→R)
    (h0 : p 0=q 0) (h1 : p 1=q 1) (h2 : p 2=q 2) (i j : Fin 3) :
    quadraticI3ShortWedge p n i j=quadraticI3ShortWedge q n i j := by
  simp only [quadraticI3ShortWedge,i3_ordinary_opening_support p q h0 h1 h2]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
