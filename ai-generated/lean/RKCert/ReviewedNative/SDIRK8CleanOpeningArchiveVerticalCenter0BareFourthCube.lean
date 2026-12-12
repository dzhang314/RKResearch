module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0FourthPeel
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ProjectedFourthPeel
import Mathlib.Tactic.Ring

@[expose] public section

/-! The extra moving center-zero right-pair factor. This is an
exact identity before reducing any polynomial or evaluating a
third jet. The newly exposed correction involves just three
stock right columns with a fixed signed stencil. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Peel
open SmallProjectiveCubicCut ArchiveQ0 ArchiveQ0.FrontSlot
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ReducedDeck
open VerticalCenter2Row0 VerticalCenter2Projected

variable {R : Type*} [CommRing R]

def centerZeroFourthCubicStencil (g v : R) (T : Kernels R) : Vectors R :=
  fun i=>-2*g^3*(v-1)*T i 0+2*g^2*(2*v-3)*T i 1-2*g*(v-2)*T i 2

private theorem cubic_correction_taps (g v : R) (T : Kernels R) (i : Fin 4) :
    2*a0 g v*T i 1+a1 g v*T i 2=
      g*v*push T (rearHead g v) i+v^3*centerZeroFourthCubicStencil g v T i := by
  simp [push,dotFour,rearHead,a0,a1,a2,centerZeroFourthCubicStencil]
  ring

def centerZeroFourthCubicHead (g u v h0 h1 : R) : Pair R :=
  let c:=normalized g u v
  let r:=archiveRawNormalizedR g u v
  let k:=reducedFrontWedge g u ![r 2,r 3,0,0]
  let T:=wordBasis g [none]
  let H:=push T (rearHop g v)
  let z:=h0*(c 0).a+h1*(c 1).a
  let y:=h0*(c 0).b+h1*(c 1).b
  ⟨(1-5*g+g*v)*z-g^2*y+skew k H (centerZeroFourthCubicStencil g v T),z⟩

/-- The right pair built from the *undivided* moving R₂,R₃.
No cancellation of R₂, of V, or of any integer occurs. -/
theorem center_zero_bare_fourth_cubic_peel (g u v h0 h1 : R)
    (e0 : archiveRawNormalizedR g u v 0=v^3*h0)
    (e1 : archiveRawNormalizedR g u v 1=v^3*h1) :
    let r:=archiveRawNormalizedR g u v
    row0P4 g u v (r 2) (r 3)=archiveScalePair (v^3) (centerZeroFourthCubicHead g u v h0 h1) := by
  let c:=normalized g u v
  let r:=archiveRawNormalizedR g u v
  let k:=reducedFrontWedge g u ![r 2,r 3,0,0]
  let T:=wordBasis g [none]
  let H:=push T (rearHop g v)
  let Z:=Y g k (W g v)
  have f : row0P4 g u v (r 2) (r 3)=⟨(1-5*g)*Z.a-g^2*Z.b+
      skew k H (fun i=>2*a0 g v*T i 1+a1 g v*T i 2),Z.a⟩ :=
    raw_center_zero_fourth_polar_formula g u v (r 2) (r 3)
  have zh : Z.a=skew k H (push T (rearHead g v)) :=
    polar_first g k (rearHop g v) (rearHead g v)
  have corr : skew k H (fun i=>2*a0 g v*T i 1+a1 g v*T i 2)=
      g*v*Z.a+v^3*skew k H (centerZeroFourthCubicStencil g v T) := by
    rw [zh]
    simp only [skew,ExteriorPencil.contract,wedge,cubic_correction_taps]
    ring
  obtain ⟨qa,qb⟩:=projected_fourth_polars g u v
  have qa' : Z.a=r 0*(c 0).a+r 1*(c 1).a := qa
  have qb' : Z.b=r 0*(c 0).b+r 1*(c 1).b := qb
  have a : Z.a=v^3*(h0*(c 0).a+h1*(c 1).a) := by
    rw [qa',show r 0=v^3*h0 from e0,show r 1=v^3*h1 from e1]
    ring
  have b : Z.b=v^3*(h0*(c 0).b+h1*(c 1).b) := by
    rw [qb',show r 0=v^3*h0 from e0,show r 1=v^3*h1 from e1]
    ring
  change row0P4 g u v (r 2) (r 3)=_
  rw [f,corr,a,b]
  simp only [centerZeroFourthCubicHead,archiveScalePair]
  congr 1
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Peel
