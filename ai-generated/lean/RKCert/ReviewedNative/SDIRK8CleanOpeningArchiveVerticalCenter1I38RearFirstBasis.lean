module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1MomentCofactors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The literal rear plane in any first-order ring y²=0.
The calibration determinant keeps its exact signed g² factor;
injectivity uses a named diagonal unit, not a selected pivot. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open SmallProjectiveCubicCut GradedPathHeight.MiddlePencil
open ArchiveQ0 ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns

variable {R : Type*} [CommRing R]

def i38RearFirstBasis (g y : R) : Bool→Vectors R
  | false=>![g*y,1,0,0]
  | true=>![0,0,1,0]

private theorem i38_rear_head_first_weights (g y : R) (nil : y^2=0) :
    a0 g (1+y)=2*g^2*y ∧ a1 g (1+y)=2*g*(1+2*y) ∧ a2 (1+y)=0 := by
  refine ⟨?_,?_,?_⟩
  · unfold a0
    linear_combination (2*g^2*(2+y))*nil
  · unfold a1
    linear_combination (-2*g*(1+2*y))*nil
  · unfold a2
    linear_combination (2*(y-1))*nil

theorem i38_rear_head_first_basis (g y : R) (nil : y^2=0) (i : Fin 4) :
    rearHead g (1+y) i=2*g*(1+2*y)*i38RearFirstBasis g y false i := by
  obtain ⟨h₀,h₁,h₂⟩:=i38_rear_head_first_weights g y nil
  fin_cases i
  · simp [rearHead,h₀,i38RearFirstBasis]
    linear_combination (-4*g^2)*nil
  · simp [rearHead,h₁,i38RearFirstBasis]
  · simp [rearHead,h₂,i38RearFirstBasis]
  · simp [rearHead,i38RearFirstBasis]

theorem i38_rear_hop_first_basis (g y : R) (nil : y^2=0) (i : Fin 4) :
    rearHop g (1+y) i=(-2*g^2*(1+y))*i38RearFirstBasis g y false i+
      (2*g*(1+2*y))*i38RearFirstBasis g y true i := by
  obtain ⟨h₀,h₁,h₂⟩:=i38_rear_head_first_weights g y nil
  fin_cases i
  · simp [rearHop,h₀,i38RearFirstBasis]
    linear_combination (-2*g^3)*nil
  · simp [rearHop,h₀,h₁,i38RearFirstBasis] <;> ring
  · simp [rearHop,h₁,h₂,i38RearFirstBasis]
  · simp [rearHop,h₂,i38RearFirstBasis]

theorem i38_rear_W_first_basis (g y : R) (nil : y^2=0) :
    W g (1+y)=scaleKernel (-4*g^2*(1+4*y))
      (view (i38RearFirstBasis g y false) (i38RearFirstBasis g y true)) := by
  have e : -(2*g*(1+2*y))^2=-4*g^2*(1+4*y) := by
    linear_combination (-16*g^2)*nil
  funext i j
  calc
    _=(-(2*g*(1+2*y))^2)*
        view (i38RearFirstBasis g y false) (i38RearFirstBasis g y true) i j := by
      simp only [W,view,wedge,i38_rear_head_first_basis g y nil,i38_rear_hop_first_basis g y nil]
      ring
    _=_ := by rw [e]; rfl

def i38RearCalAlpha (g y : R) : R := g*(y-1)
def i38RearCalKappa (g y : R) : R := 1-g*y

def i38RearCalRow (g y : R) : Fin 3→Segre.Col R :=
  let a:=i38RearCalAlpha g y
  let k:=i38RearCalKappa g y
  ![⟨-g*a,a,1⟩,⟨a-g,1,0⟩,⟨a-g*k,k-3*a,-5⟩]

def i38RearCalDot (p q : Segre.Col R) : R :=
  p.a*q.a+p.b*q.b+p.c*q.c

def i38RearFirstCalibrate (g y : R) (p : Segre.Col R) : Segre.Col R :=
  ⟨i38RearCalDot (i38RearCalRow g y 0) p,i38RearCalDot (i38RearCalRow g y 1) p,
    i38RearCalDot (i38RearCalRow g y 2) p⟩

theorem i38_rear_first_calibration_det (g y : R) :
    Segre.det (i38RearCalRow g y 0) (i38RearCalRow g y 1) (i38RearCalRow g y 2)=g^2*(y^2-1) := by
  simp [Segre.det,i38RearCalRow,i38RearCalAlpha,i38RearCalKappa]
  ring

private theorem i38_calibration_first_recover (g y : R) (p : Segre.Col R) :
    g^2*(y^2-1)*p.a=
      (i38RearCalKappa g y+2*i38RearCalAlpha g y)*(i38RearFirstCalibrate g y p).b-
        (i38RearFirstCalibrate g y p).c-5*(i38RearFirstCalibrate g y p).a := by
  simp [i38RearFirstCalibrate,i38RearCalDot,i38RearCalRow,i38RearCalAlpha,i38RearCalKappa]
  ring

theorem i38_rear_first_calibration_live (g y : R) (nil : y^2=0) (live : IsUnit g)
    (p : Segre.Col R) (zero : i38RearFirstCalibrate g y p=⟨0,0,0⟩) :
    p=⟨0,0,0⟩ := by
  have h:=i38_calibration_first_recover g y p
  rw [zero,nil] at h
  have hp : g^2*p.a=0 := by linear_combination -h
  obtain ⟨w,inv⟩:=isUnit_iff_exists_inv'.mp live
  have u : w^2*g^2=1 := by rw [←mul_pow,inv,one_pow]
  have pa : p.a=0 := by
    calc
      _=(w^2*g^2)*p.a := by rw [u,one_mul]
      _=w^2*(g^2*p.a) := by rw [mul_assoc]
      _=0 := by rw [hp,mul_zero]
  have qb:=congrArg Segre.Col.b zero
  have qc:=congrArg Segre.Col.a zero
  have pb : p.b=0 := by simp [i38RearFirstCalibrate,i38RearCalDot,i38RearCalRow,pa] at qb; exact qb
  have pc : p.c=0 := by simp [i38RearFirstCalibrate,i38RearCalDot,i38RearCalRow,pa,pb] at qc; exact qc
  cases p
  simp_all

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
