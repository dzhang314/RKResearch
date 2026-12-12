module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0ShiftedMomentEuler
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0MomentPolarEulerSecond
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0ShiftedMomentEuler
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0MomentPolarEulerSecond
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact third lower polar: e03+e12 shifts to e(-1,3)+2 e02.
The repeated-column term e11 is zero by antisymmetry of each
of the three polars. This leaves the negative boundary intact. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
open Polynomial SmallProjectiveCubicCut ArchiveQ0
open ArchiveQ0.ExteriorPencil
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (add scale)

variable {R : Type*} [CommRing R]

private theorem old_pole_as_shifted (p q : Vectors R[X]) (j k : ℕ) :
    secondPole p q j k=shiftedRightPolar (X:R[X]) p q (j+1) (k+1) := by
  simp only [secondPole,secondBracket,shiftedRightPolar,rightMomentBracket,m_succ,t_succ,l_succ]

private theorem shifted_right_polar_diagonal (a : R) (p q : Vectors R) (j : ℕ) :
    shiftedRightPolar a p q j j=⟨0,0,0⟩ := by
  simp only [shiftedRightPolar,rightMomentBracket]
  congr 1 <;> ring

private theorem shifted_euler_polar (p q : Vectors R[X]) (hp : EulerHom 3 p) (hq : EulerHom 2 q)
    (j k : ℕ) (j0 : 0<j) (j4 : j≤4) (k0 : 0<k) (k4 : k≤4) :
    let U:=shiftedRightPolar (X:R[X]) p q
    X*(U j k).a.derivative=(7+(j:R[X])+(k:R[X]))*(U j k).a-
      (U (j-1) k).a-(U j (k-1)).a ∧
    X*(U j k).b.derivative=(6+(j:R[X])+(k:R[X]))*(U j k).b-
      (U (j-1) k).b-(U j (k-1)).b ∧
    X*(U j k).c.derivative=(7+(j:R[X])+(k:R[X]))*(U j k).c-
      (U (j-1) k).c-(U j (k-1)).c := by
  have tt:=shifted_euler_moment_bracket 1 1 p q hp hq j k j0 j4 k0 k4
  have mt:=shifted_euler_moment_bracket 0 1 p q hp hq j k j0 j4 k0 k4
  have tm:=shifted_euler_moment_bracket 1 0 p q hp hq j k j0 j4 k0 k4
  have lt:=shifted_euler_moment_bracket 2 1 p q hp hq j k j0 j4 k0 k4
  have tl:=shifted_euler_moment_bracket 1 2 p q hp hq j k j0 j4 k0 k4
  have useM : shiftedEulerFamily (R:=R) 0=shiftedRightMoment := by
    funext u n
    simp [shiftedEulerFamily]
  have useT : shiftedEulerFamily (R:=R) 1=shiftedRightT (X:R[X]) := by
    funext u n
    simp [shiftedEulerFamily]
  have useL : shiftedEulerFamily (R:=R) 2=shiftedRightL := by
    funext u n
    simp [shiftedEulerFamily]
  simp [useT,shiftedEulerOffset] at tt
  simp [useM,useT,shiftedEulerOffset] at mt tm
  simp [useL,useT,shiftedEulerOffset] at lt tl
  dsimp only
  refine ⟨?_,?_,?_⟩
  · simp only [shiftedRightPolar]
    linear_combination tt
  · simp only [shiftedRightPolar,derivative_add]
    linear_combination mt+tm
  · simp only [shiftedRightPolar,derivative_add]
    linear_combination lt+tl

noncomputable def thirdRightPolar (p q : Vectors R[X]) : Segre.Col R[X] :=
  add (shiftedRightPolar (X:R[X]) p q 0 4)
    (scale 2 (shiftedRightPolar (X:R[X]) p q 1 3))

/-- Correct coefficient order and weights 12,11,12 for the
third derivative's right lower shift. No third jet yet. -/
theorem center_zero_Y_euler_polar_third (p q : Vectors R[X]) (hp : EulerHom 3 p) (hq : EulerHom 2 q) :
    let E:=Y (X:R[X]) (view p q) zeroE03PlusE12
    let F:=thirdRightPolar p q
    X*E.a.derivative=12*E.a-F.a ∧
    X*E.b.derivative=11*E.b-F.b ∧
    X*E.c.derivative=12*E.c-F.c := by
  let U:=shiftedRightPolar (X:R[X]) p q
  have read : Y (X:R[X]) (view p q) zeroE03PlusE12=add (U 1 4) (U 2 3) := by
    rw [moment_second_pole_read,old_pole_as_shifted,old_pole_as_shifted]
  have diag : U 2 2=(⟨0,0,0⟩:Segre.Col R[X]) := shifted_right_polar_diagonal X p q 2
  have za : (U 2 2).a=0 := congrArg Segre.Col.a diag
  have zb : (U 2 2).b=0 := congrArg Segre.Col.b diag
  have zc : (U 2 2).c=0 := congrArg Segre.Col.c diag
  obtain ⟨a₀,b₀,c₀⟩:=shifted_euler_polar p q hp hq 1 4 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨a₁,b₁,c₁⟩:=shifted_euler_polar p q hp hq 2 3 (by decide) (by decide) (by decide) (by decide)
  dsimp only
  rw [read]
  refine ⟨?_,?_,?_⟩
  · simp only [thirdRightPolar,add,scale,derivative_add]
    linear_combination a₀+a₁-za
  · simp only [thirdRightPolar,add,scale,derivative_add]
    linear_combination b₀+b₁-zb
  · simp only [thirdRightPolar,add,scale,derivative_add]
    linear_combination c₀+c₁-zc

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
