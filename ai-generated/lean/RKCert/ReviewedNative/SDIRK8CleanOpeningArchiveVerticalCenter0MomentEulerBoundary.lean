module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0MomentEuler
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The missing negative right column in the center-zero third Euler
shift. The mass index is i, not i-1; no negative factorial is used.
This leaf does not evaluate a third jet or a quotient. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
open Polynomial IntegralWord ArchiveQ0 ArchiveQ0.ExteriorPencil

variable {R : Type*} [CommRing R]

noncomputable def eulerMneg (p : Vectors R[X]) : R[X] :=
  dotFour p (fun i=>(mass i.val:R[X]))

noncomputable def eulerTneg (p : Vectors R[X]) : R[X] :=
  eulerM p 0-X*eulerMneg p

noncomputable def eulerLneg (p : Vectors R[X]) : R[X] :=
  eulerMneg p

/-- At j=0 the lower shift is the actual column with mass m_i,
rather than the old column 0 or a zero column. -/
theorem euler_m_shift_zero (d : ℕ) (p : Vectors R[X]) (hom : EulerHom d p) :
    (X:R[X])*(eulerM p 0).derivative=
      ((d:R[X])+1)*eulerM p 0-eulerMneg p := by
  have massRel (i : Fin 4) : (mass i.val:R[X])=
      ((i.val:R[X])+1)*(mass (i.val+1):R[X]) := by
    have b : i.val≤7 := by omega
    have e:=congrArg (fun n : ℕ=>(n:R[X])) (mass_step b)
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] using e
  have lowerMass : eulerMneg p=dotFour p
      (fun i=>((i.val:R[X])+1)*(mass (i.val+1):R[X])) :=
    congrArg (dotFour p) (funext massRel)
  rw [lowerMass]
  simp only [eulerM,dotFour,derivative_add,derivative_mul,
    derivative_natCast,mul_zero,add_zero]
  linear_combination
    (mass ((0:Fin 4).val+1):R[X])*(hom 0)+
    (mass ((1:Fin 4).val+1):R[X])*(hom 1)+
    (mass ((2:Fin 4).val+1):R[X])*(hom 2)+
    (mass ((3:Fin 4).val+1):R[X])*(hom 3)

theorem euler_t_shift_zero (d : ℕ) (p : Vectors R[X]) (hom : EulerHom d p) :
    (X:R[X])*(eulerT p 0).derivative=
      ((d:R[X])+2)*eulerT p 0-eulerTneg p := by
  have e:=euler_m_shift_zero d p hom
  have f:=euler_m_shift d 1 p (by decide) (by decide) hom
  simp only [Nat.cast_one,Nat.sub_self] at f
  simp only [eulerT,eulerTneg,Nat.zero_add,derivative_sub,derivative_mul,derivative_X,one_mul]
  linear_combination f-(X:R[X])*e

theorem euler_l_shift_zero (d : ℕ) (p : Vectors R[X]) (hom : EulerHom d p) :
    (X:R[X])*(eulerL p 0).derivative=
      ((d:R[X])+2)*eulerL p 0-eulerLneg p := by
  have e:=euler_m_shift_zero d p hom
  have f:=euler_m_shift d 1 p (by decide) (by decide) hom
  simp only [Nat.cast_one,Nat.sub_self] at f
  simp only [eulerL,eulerLneg,Nat.zero_add,Nat.cast_one,one_mul,derivative_sub]
  linear_combination e-f

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
