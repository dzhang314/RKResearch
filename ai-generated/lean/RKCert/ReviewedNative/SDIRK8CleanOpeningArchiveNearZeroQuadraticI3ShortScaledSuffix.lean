module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortSuffixBudgets
import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact physical common suffix of both scaled middle slots.
No tape fits or nonzero scaling assumptions enter this identity. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial SmallProjectiveCubicCut
open VerticalCenter1Sparse (rearScaledDeck rearSlotWeights)
open VerticalCenter2Suffix (readSuffix suffixWord)

variable {K : Type*} [CommRing K]

theorem quadratic_I3_short_scaled_suffix (u v s : K[X]) (q : Fin 4→K[X])
    (h1 : (q 1).coeff 0=0) (h2 : (q 2).coeff 0=0) (T : ℕ→K[X]) (j : ℕ) :
    let p:=quadraticI3ShortDeck u v q
    let Lx:=s*quadraticI3LeftCore X u v (q 0) (q 2).divX
    let Lz:=s*(p 3).z
    let P:=s*quadraticI3LeftMassCore X v u (q 0) (q 1).divX
    let F:=s*quadraticI3LeftDefectCore X v u (q 0) (q 1).divX
    readSuffix X (rearScaledDeck s s p) T j=
      quadraticI3SuffixHead (quadraticI3SuffixFromBands X (quadraticI3SuffixBands Lx Lz P F)) T j := by
  let g : K[X]:=X
  let p:=quadraticI3ShortDeck u v q
  let Lx:=s*quadraticI3LeftCore X u v (q 0) (q 2).divX
  let Lz:=s*(p 3).z
  let P:=s*quadraticI3LeftMassCore X v u (q 0) (q 1).divX
  let F:=s*quadraticI3LeftDefectCore X v u (q 0) (q 1).divX
  have a : rearScaledDeck s s p 3=(⟨g*Lx,Lz⟩:Pair K[X]) := by
    change archiveScalePair s (p 3)=(⟨g*Lx,Lz⟩:Pair K[X])
    have hx : (p 3).x=g*quadraticI3LeftCore X u v (q 0) (q 2).divX :=
      quadratic_I3_short_deck_left_x u v q h2
    simp only [archiveScalePair,hx,Lx,Lz]
    congr 1 <;> ring
  obtain ⟨hz,hx⟩:=quadratic_I3_short_right_mass_defect u v q h1
  have b : rearScaledDeck s s p 4=(⟨(1-4*g)*P+g*F,P⟩:Pair K[X]) := by
    change archiveScalePair s (p 4)=(⟨(1-4*g)*P+g*F,P⟩:Pair K[X])
    change (p 4).z=quadraticI3LeftMassCore X v u (q 0) (q 1).divX at hz
    change (p 4).x=(1-4*g)*quadraticI3LeftMassCore X v u (q 0) (q 1).divX+
      g*quadraticI3LeftDefectCore X v u (q 0) (q 1).divX at hx
    simp only [archiveScalePair,hz,hx,P,F]
    congr 1 <;> ring
  change readSuffix g (rearScaledDeck s s p) T j=
    quadraticI3SuffixHead (quadraticI3SuffixFromBands g (quadraticI3SuffixBands Lx Lz P F)) T j
  simp only [readSuffix,suffixWord,a,b]
  exact quadratic_I3_mass_defect_suffix_read g Lx Lz P F T j

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
