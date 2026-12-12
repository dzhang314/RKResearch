module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveExteriorPencil
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The finite moment stencil underlying the exact center-zero
first slope. These Euler shifts work integrally, without cancelling
X, after the stock mass recurrence for i+j≤7. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
open Polynomial IntegralWord ArchiveQ0 ArchiveQ0.ExteriorPencil

variable {R : Type*} [CommRing R]

def EulerHom (d : ℕ) (p : Vectors R[X]) : Prop :=
  ∀ i, (X:R[X])*(p i).derivative=((d:R[X])-(i.val:R[X]))*p i

noncomputable def eulerM (p : Vectors R[X]) (j : ℕ) : R[X] :=
  dotFour p (fun i=>(mass (i.val+j+1):R[X]))

noncomputable def eulerT (p : Vectors R[X]) (j : ℕ) : R[X] :=
  eulerM p (j+1)-X*eulerM p j

noncomputable def eulerL (p : Vectors R[X]) (j : ℕ) : R[X] :=
  eulerM p j-(((j+1:ℕ):R[X]))*eulerM p (j+1)

theorem euler_m_shift (d j : ℕ) (p : Vectors R[X])
    (positive : 0<j) (cap : j≤4) (hom : EulerHom d p) :
    (X:R[X])*(eulerM p j).derivative=
      ((d:R[X])+(j:R[X])+1)*eulerM p j-eulerM p (j-1) := by
  have m (i : Fin 4) : (mass (i.val+(j-1)+1):R[X])=
      ((i.val:R[X])+(j:R[X])+1)*(mass (i.val+j+1):R[X]) := by
    have b : i.val+j≤7 := by omega
    have e := congrArg (fun n : ℕ=>(n:R[X])) (mass_step b)
    rw [show i.val+(j-1)+1=i.val+j by omega]
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] using e
  simp only [eulerM,dotFour,derivative_add,derivative_mul,derivative_natCast,mul_zero,add_zero]
  rw [m 0,m 1,m 2,m 3]
  linear_combination
    (mass ((0:Fin 4).val+j+1):R[X])*(hom 0)+
    (mass ((1:Fin 4).val+j+1):R[X])*(hom 1)+
    (mass ((2:Fin 4).val+j+1):R[X])*(hom 2)+
    (mass ((3:Fin 4).val+j+1):R[X])*(hom 3)

theorem euler_t_shift (d j : ℕ) (p : Vectors R[X])
    (positive : 0<j) (cap : j≤3) (hom : EulerHom d p) :
    (X:R[X])*(eulerT p j).derivative=
      ((d:R[X])+(j:R[X])+2)*eulerT p j-eulerT p (j-1) := by
  have e:=euler_m_shift d j p positive (by omega) hom
  have f:=euler_m_shift d (j+1) p (by omega) (by omega) hom
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at f
  have k : j-1+1=j := by omega
  simp only [eulerT,k,derivative_sub,derivative_mul,derivative_X,one_mul]
  linear_combination f-(X:R[X])*e

theorem euler_l_shift (d j : ℕ) (p : Vectors R[X])
    (positive : 0<j) (cap : j≤3) (hom : EulerHom d p) :
    (X:R[X])*(eulerL p j).derivative=
      ((d:R[X])+(j:R[X])+2)*eulerL p j-eulerL p (j-1) := by
  have e:=euler_m_shift d j p positive (by omega) hom
  have f:=euler_m_shift d (j+1) p (by omega) (by omega) hom
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at f
  have k : j-1+1=j := by omega
  simp only [eulerL,k,derivative_sub,derivative_mul,derivative_natCast,zero_mul,zero_add]
  simp only [Nat.cast_add,Nat.cast_one]
  linear_combination e-((j:R[X])+1)*f

noncomputable def homogeneous3 (a : Fin 4→R) : Vectors R[X] :=
  ![C (a 0)*X^3,C (a 1)*X^2,C (a 2)*X,C (a 3)]

noncomputable def homogeneous2 (a : Fin 3→R) : Vectors R[X] :=
  ![C (a 0)*X^2,C (a 1)*X,C (a 2),0]

theorem homogeneous3_euler (a : Fin 4→R) : EulerHom 3 (homogeneous3 a) := by
  intro i
  fin_cases i <;> simp [homogeneous3]
  all_goals
    try rw [show C (2:R)=(2:R[X]) from map_ofNat (C : R→+*R[X]) 2]
    ring

theorem homogeneous2_euler (a : Fin 3→R) : EulerHom 2 (homogeneous2 a) := by
  intro i
  fin_cases i <;> simp [homogeneous2] <;> ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
