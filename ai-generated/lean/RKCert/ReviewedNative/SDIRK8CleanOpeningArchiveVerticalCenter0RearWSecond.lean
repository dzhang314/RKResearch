module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0MomentPolarEulerSecond
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0SparseRear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The actual moving rear W, modulo the cube of its opposite
opening, has a three-stencil representation. The scalar is exactly
minus the square of the original tap, not a chosen normalization. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
open SmallProjectiveCubicCut ArchiveQ0 ArchiveQ0.FrontSlot
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open VerticalCenter0Sparse
open VerticalCenter0Head (zeroE13)

variable {R : Type*} [CommRing R]

def centerZeroRearStencil (t z : R) : Kernels R :=
  addKernel e23 (addKernel (scaleKernel t zeroE13) (scaleKernel z zeroE03PlusE12))

/-- No tap is cancelled. The order-two coefficients use the
specific stock signs of W03, W12 and W13. -/
theorem center_zero_rear_W_cube_zero (g v half : R) (inv : (2:R)*half=1) (nil : v^3=0) :
    W g v=scaleKernel (-((a2 v)^2)) (centerZeroRearStencil (g*v) (half*g^2*v^2)) := by
  let t:=g*v
  let z:=half*g^2*v^2
  have aa : a0 g v=z*a2 v := by
    dsimp only [z,a0,a2]
    linear_combination 2*g^2*v^2*inv+g^2*(2-10*half+8*half*v-2*half*v^2)*nil
  have bb : a1 g v=t*a2 v := by
    dsimp only [t,a1,a2]
    linear_combination g*(4-2*v)*nil
  have zz : z*z=0 := by
    dsimp only [z]
    linear_combination half^2*g^4*v*nil
  have zt : z*t=0 := by
    dsimp only [z,t]
    linear_combination half*g^3*nil
  have tt : t*t=2*z := by
    dsimp only [z,t]
    linear_combination -(g^2*v^2)*inv
  change W g v=scaleKernel (-((a2 v)^2)) (centerZeroRearStencil t z)
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [W,view,wedge,rearHop,rearHead,aa,bb,
      centerZeroRearStencil,e23,zeroE13,zeroE03PlusE12,addKernel,scaleKernel]
  all_goals ring_nf
  · linear_combination -((a2 v)^2)*zz
  · linear_combination -((a2 v)^2)*zt
  · linear_combination (a2 v)^2*zz
  · linear_combination -((a2 v)^2)*tt
  · linear_combination (a2 v)^2*zt
  · linear_combination (a2 v)^2*tt

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
