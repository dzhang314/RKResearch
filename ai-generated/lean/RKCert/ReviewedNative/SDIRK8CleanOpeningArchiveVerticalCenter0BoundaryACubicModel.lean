module

public import RKCert.ReviewedNative.MonicCoefficientModel
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0BoundaryAScalar
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! One model checkpoint only: the negative (-1,3) first polar,
read via three upper coefficients of the projected kernel.
No X-jet, raw incidence determinant, or other polar is computed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0BoundaryCheckpoint
open MonicCoefficientModel VerticalCenter0Euler

local instance : Fact (1<1031) := ⟨by decide⟩

def centerTail : Fin 3→ZMod 1031 := ![-565,-675,-284]
abbrev Cubic := Model (n:=2) centerTail

def fromCoeffs (a : List ℕ) : Cubic := ofCoeffs (fun i=>(a.getD i.val 0:ZMod 1031))
def centerA : Cubic := generator

noncomputable def negativeBoundaryA : Cubic :=
  let a:=centerA
  let u:=(559:Cubic)
  let r₂:=fromCoeffs [550,439,671]
  let r₃:=fromCoeffs [882,754,322]
  let A:=2*a^2*u^2*(u-1)
  let B:= -2*a*u*(2*u-1)*(u-2)
  let C:=2*(u-1)^2*(u-2)
  let q₁:=(-4*u*a^4)*r₂+A^2*r₃
  let q₂:=(4*a^3*(2*u-1))*r₂+A*B*r₃
  let q₃:=(-4*a^2*(u-1))*r₂+A*C*r₃
  zeroBoundaryARead a q₁ q₂ q₃

/-- Independently recorded negative-column coefficient. This is
one scalar in one degree-three model, not an actual head unit. -/
theorem negative_boundary_a_model : negativeBoundaryA=fromCoeffs [668,236,219] := by
  decide

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0BoundaryCheckpoint
