module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortRightMassDefect
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ShortDeck


@[expose] public section

/-! The literal original marked columnCross, before the short-deck division. It has an outside X; the defect inside the short coordinate has one more. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial SmallProjectiveCubicCut
open GradedPathHeight.MiddlePencil (colCross)

theorem quadratic_I3_right_marked_two_shifts {K : Type*} [CommRing K] (u v : K[X]) (q : Fin 4→K[X])
    (h1 : (q 1).coeff 0=0) (h2 : (q 2).coeff 0=0) :
    colCross (archiveCofactorTable X u v q [none]) (archiveCofactorTable X u v q [some 0])=
      (X:K[X])*((1-4*X)*(quadraticI3ShortDeck u v q 4).z+
        X*quadraticI3LeftDefectCore X v u (q 0) (q 1).divX) := by
  let s:=quadraticI3ShortDeck u v q 4
  let p:=quadraticI3LeftMassCore X v u (q 0) (q 1).divX
  let f:=quadraticI3LeftDefectCore X v u (q 0) (q 1).divX
  have hx:=congrArg (fun deck : Fin 6→Pair K[X] => (deck 4).x)
    (quadratic_I3_short_deck_eq u v q h1 h2)
  change (archiveCofactorMiddle (X:K[X]) u v q false).x=X*s.x at hx
  obtain ⟨hm,hf⟩:=quadratic_I3_short_right_mass_defect u v q h1
  change s.z=p at hm
  change s.x=(1-4*(X:K[X]))*p+X*f at hf
  change (archiveCofactorMiddle (X:K[X]) u v q false).x=X*((1-4*X)*s.z+X*f)
  rw [hx,hf,hm]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
