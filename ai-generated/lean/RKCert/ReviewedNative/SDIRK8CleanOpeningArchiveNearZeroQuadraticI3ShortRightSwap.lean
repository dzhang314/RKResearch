module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3MiddleTranspose
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3ShortCut
import Mathlib.Algebra.Polynomial.Inductions

@[expose] public section

/-! Exact post-division transport for the right middle pair.
The diagonal of the swapped left x survives as one outside X.
There is no division or cancellation in a truncated ring. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial SmallProjectiveCubicCut

variable {R : Type*} [CommRing R]

private theorem i3_polynomial_divX_sub (f h : R[X]) : (f-h).divX=f.divX-h.divX := by
  ext n
  simp only [coeff_divX,coeff_sub]

theorem quadratic_I3_short_right_z_swap (u v : R[X]) (q : Fin 4→R[X]) :
    (quadraticI3ShortDeck u v q 4).z=(quadraticI3ShortDeck v u (quadraticI3SwapCofactors q) 3).z := by
  let p:=archiveCofactorMiddle (X:R[X]) u v q false
  let s:=archiveCofactorMiddle (X:R[X]) v u (quadraticI3SwapCofactors q) true
  have h : p=(⟨s.z-s.x,s.z⟩:Pair R[X]) := quadratic_I3_right_middle_transpose X u v q
  have hz:=congrArg (fun a : Pair R[X]=>a.z) h
  change p.z=s.z at hz
  change p.z.divX=s.z.divX
  rw [hz]

theorem quadratic_I3_short_right_x_of_swap (u v : R[X]) (q : Fin 4→R[X]) (h1 : (q 1).coeff 0=0) :
    (quadraticI3ShortDeck u v q 4).x=(quadraticI3ShortDeck u v q 4).z-
      (X:R[X])*quadraticI3LeftCore X v u (q 0) (q 1).divX := by
  let p:=archiveCofactorMiddle (X:R[X]) u v q false
  let s:=archiveCofactorMiddle (X:R[X]) v u (quadraticI3SwapCofactors q) true
  have h : p=(⟨s.z-s.x,s.z⟩:Pair R[X]) := quadratic_I3_right_middle_transpose X u v q
  have hx : p.x=s.z-s.x := congrArg (fun a : Pair R[X]=>a.x) h
  have hz:=congrArg (fun a : Pair R[X]=>a.z) h
  change p.z=s.z at hz
  have hq : ((quadraticI3SwapCofactors q) 2).coeff 0=0 := h1
  have hs : s.x.divX=(X:R[X])*quadraticI3LeftCore X v u (q 0) (q 1).divX :=
    quadratic_I3_short_deck_left_x v u (quadraticI3SwapCofactors q) hq
  change p.x.divX=p.z.divX-(X:R[X])*quadraticI3LeftCore X v u (q 0) (q 1).divX
  rw [hx,hz,i3_polynomial_divX_sub,hs]

theorem actual_quadratic_W0_I3_short_right_x_of_swap {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb
    (quadraticI3ShortDeck u v q 4).x=(quadraticI3ShortDeck u v q 4).z-
      (X:K[X])*quadraticI3LeftCore X v u (q 0) (q 1).divX :=
  quadratic_I3_short_right_x_of_swap _ _ _ (actual_quadratic_W0_short_input_zeros a b ha hb).1

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
