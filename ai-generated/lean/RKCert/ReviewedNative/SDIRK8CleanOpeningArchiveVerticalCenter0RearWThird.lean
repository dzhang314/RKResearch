module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0ActualUpperKernel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The literal moving rear W stencil modulo the fourth power.
Its four-multiple is exact without an inverse of a tap, 2, or
3. Only the six upper entries used by the exterior read enter. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
open SmallProjectiveCubicCut ArchiveQ0
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open VerticalCenter0Sparse (kernelUpper)

variable {R : Type*} [CommRing R]

/-- Exact orientation 01,02,03,12,13,23. -/
def centerZeroRearFourthCleared (g v : R) : Fin 6→R :=
  ![0,2*g^3*v^3,g^2*(2*v^2+3*v^3),g^2*(2*v^2-3*v^3),4*g*(v-v^3),4]

private theorem raw_w_upper (g v : R) :
    let A:=a0 g v
    let B:=a1 g v
    let C:=a2 v
    kernelUpper (W g v)=![-A^2,-A*B,-A*C,A*C-B^2,-B*C,-C^2] := by
  dsimp only
  funext i
  fin_cases i <;> simp [kernelUpper,W,view,wedge,rearHop,rearHead] <;> ring

theorem center_zero_rear_w_four_cleared (g v : R) (nil : v^4=0) :
    kernelUpper (scaleKernel (4:R) (W g v))=
      fun i=>(-(a2 v)^2)*centerZeroRearFourthCleared g v i := by
  let A:=a0 g v
  let B:=a1 g v
  let C:=a2 v
  let t:=g*(v-v^3)
  let z:=g^2*(2*v^2+3*v^3)
  have ha : 4*A=z*C := by
    dsimp only [A,z,C,a0,a2]
    linear_combination g^2*(-14+20*v-6*v^2)*nil
  have hb : B=t*C := by
    dsimp only [B,t,C,a1,a2]
    linear_combination g*(8-8*v+2*v^2)*nil
  have tt : t^2=g^2*v^2 := by
    dsimp only [t]
    linear_combination g^2*(v^2-2)*nil
  have zt : z*t=2*g^3*v^3 := by
    dsimp only [z,t]
    linear_combination g^3*(3-2*v-3*v^2)*nil
  have a2z : 4*A^2=0 := by
    dsimp only [A,a0]
    linear_combination 16*g^4*(v-1)^2*nil
  have sc : kernelUpper (scaleKernel (4:R) (W g v))=
      fun i=>4*kernelUpper (W g v) i := by
    funext i
    fin_cases i <;> rfl
  rw [sc,raw_w_upper]
  funext i
  fin_cases i
  · change 4*(-A^2)=(-C^2)*0
    linear_combination -a2z
  · change 4*(-A*B)=(-C^2)*(2*g^3*v^3)
    calc
      _= -(4*A)*t*C := by rw [hb]; ring
      _=(-C^2)*(z*t) := by rw [ha]; ring
      _=_ := by rw [zt]
  · change 4*(-A*C)=(-C^2)*z
    calc
      _= -(4*A)*C := by ring
      _=_ := by rw [ha]; ring
  · change 4*(A*C-B^2)=(-C^2)*(g^2*(2*v^2-3*v^3))
    calc
      _=(4*A)*C-4*t^2*C^2 := by rw [hb]; ring
      _=_ := by rw [ha,tt]; dsimp only [z]; ring
  · change 4*(-B*C)=(-C^2)*(4*g*(v-v^3))
    rw [hb]
    dsimp only [t]
    ring
  · change 4*(-C^2)=(-C^2)*4
    exact mul_comm _ _

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
