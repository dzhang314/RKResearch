module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0ThreeMomentPolars
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0MomentEulerBoundary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Euler's rule at arbitrary finite right slots, including the
shift from ordinary slot zero to the negative moment. This only
forms the two-column lower shift; no third coefficient is evaluated. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
open Polynomial SmallProjectiveCubicCut ArchiveQ0
open ArchiveQ0.ExteriorPencil

variable {R : Type*} [CommRing R]

private theorem m_succ (p : Vectors R[X]) (j : ℕ) :
    shiftedRightMoment p (j+1)=eulerM p j := by
  simp only [shiftedRightMoment,eulerM,Nat.add_assoc]

private theorem t_succ (p : Vectors R[X]) (j : ℕ) :
    shiftedRightT (X:R[X]) p (j+1)=eulerT p j := by
  simp only [shiftedRightT,eulerT,m_succ]

private theorem l_succ (p : Vectors R[X]) (j : ℕ) :
    shiftedRightL p (j+1)=eulerL p j := by
  simp only [shiftedRightL,eulerL,m_succ]

private theorem l_zero (p : Vectors R[X]) :
    shiftedRightL p 0=eulerLneg p := by
  simp only [shiftedRightL,Nat.cast_zero,zero_mul,sub_zero]
  rfl

/-- Computational input families M,T,L, in that order. -/
noncomputable def shiftedEulerFamily (f : Fin 3) (p : Vectors R[X]) (n : ℕ) : R[X] :=
  ![shiftedRightMoment p n,shiftedRightT X p n,shiftedRightL p n] f

def shiftedEulerOffset (f : Fin 3) : ℕ := ![0,1,1] f

theorem shifted_euler_family (f : Fin 3) (d n : ℕ) (p : Vectors R[X])
    (lo : 0<n) (hi : n≤4) (hom : EulerHom d p) :
    (X:R[X])*(shiftedEulerFamily f p n).derivative=
      ((d:R[X])+(n:R[X])+(shiftedEulerOffset f:R[X]))*shiftedEulerFamily f p n-
        shiftedEulerFamily f p (n-1) := by
  rcases n with _|n
  · omega
  rcases n with _|j
  · fin_cases f
    · have h : shiftedRightMoment p 0=eulerMneg p := by
        simp only [shiftedRightMoment,eulerMneg,Nat.add_zero]
      simpa [shiftedEulerFamily,shiftedEulerOffset,m_succ,h] using euler_m_shift_zero d p hom
    · have h : shiftedRightT (X:R[X]) p 0=eulerTneg p := rfl
      simp [shiftedEulerFamily,shiftedEulerOffset,t_succ,h]
      linear_combination euler_t_shift_zero d p hom
    · simp [shiftedEulerFamily,shiftedEulerOffset,l_succ,l_zero]
      linear_combination euler_l_shift_zero d p hom
  · have lo' : 0<j+1 := by omega
    have hi' : j+1≤3 := by omega
    fin_cases f
    · have h:=euler_m_shift d (j+1) p lo' (by omega) hom
      simp [shiftedEulerFamily,shiftedEulerOffset,Nat.succ_eq_add_one,m_succ]
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at h
      linear_combination h
    · have h:=euler_t_shift d (j+1) p lo' hi' hom
      simp [shiftedEulerFamily,shiftedEulerOffset,Nat.succ_eq_add_one,t_succ]
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at h
      linear_combination h
    · have h:=euler_l_shift d (j+1) p lo' hi' hom
      simp [shiftedEulerFamily,shiftedEulerOffset,Nat.succ_eq_add_one,l_succ]
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at h
      linear_combination h

/-- Euler on the oriented bracket lowers either right index.
There is no floor at the physical slot zero. -/
theorem shifted_euler_moment_bracket (f h : Fin 3) (p q : Vectors R[X])
    (hp : EulerHom 3 p) (hq : EulerHom 2 q) (j k : ℕ)
    (j0 : 0<j) (j4 : j≤4) (k0 : 0<k) (k4 : k≤4) :
    let F:=shiftedEulerFamily f
    let H:=shiftedEulerFamily h
    (X:R[X])*(rightMomentBracket F H p q j k).derivative=
      (5+(j:R[X])+(k:R[X])+(shiftedEulerOffset f:R[X])+(shiftedEulerOffset h:R[X]))*
        rightMomentBracket F H p q j k-
        rightMomentBracket F H p q (j-1) k-rightMomentBracket F H p q j (k-1) := by
  let F : Vectors R[X]→ℕ→R[X]:=shiftedEulerFamily f
  let H : Vectors R[X]→ℕ→R[X]:=shiftedEulerFamily h
  have pf:=shifted_euler_family f 3 j p j0 j4 hp
  have qf:=shifted_euler_family f 2 j q j0 j4 hq
  have ph:=shifted_euler_family h 3 k p k0 k4 hp
  have qh:=shifted_euler_family h 2 k q k0 k4 hq
  change (X:R[X])*(rightMomentBracket F H p q j k).derivative=_
  simp only [rightMomentBracket,derivative_sub,derivative_mul,Nat.cast_ofNat] at *
  linear_combination H q k*pf+F p j*qh-H p k*qf-F q j*ph

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
