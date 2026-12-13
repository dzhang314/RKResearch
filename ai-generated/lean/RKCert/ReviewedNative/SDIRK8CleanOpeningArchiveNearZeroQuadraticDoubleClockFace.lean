module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticClockCrossedFace
public import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! At the second ordinate of the checked cubic, the centred
residue has exact order two. This is a statement about the
first face only; it pays no positive diagonal coefficient. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial

variable {K : Type*} [Field K] [CharZero K]

noncomputable def quadraticDoubleOrdinate (b : K) : K := (27 + 15*b)/2

noncomputable def quadraticDoubleSeed (b : K) : K[X] :=
  C ((3 + b)/2) + X*C (quadraticDoubleOrdinate b)

private theorem quadratic_double_shifted_residue (F : K[X]) (A b : K)
    (hb : b ^ 2 = 3) (simple : F.derivative.eval (quadraticSimpleOrdinate b) ≠ 0)
    (fit : C ((2 : K)^24)*F = C (A^3)*(C (216*(-10-6*b)) + C (104*b)*X)*
      (C (18*(-10-6*b)) + C (8*b)*X)^2) :
    (X : K[X])^2 ∣ F.taylor (quadraticDoubleOrdinate b) ∧
      (2 : K)^24*(F.taylor (quadraticDoubleOrdinate b)).coeff 2 =
        A^3*(-18*(-10-6*b))*(8*b)^2 ∧
      (F.taylor (quadraticDoubleOrdinate b)).coeff 2 ≠ 0 := by
  let k : K := -10-6*b
  let d := quadraticDoubleOrdinate b
  let s : K := (2 : K)^24
  have hs : s ≠ 0 := pow_ne_zero 24 (by norm_num)
  have h : C s*F = C (A^3)*(C (216*k) + C (104*b)*X)*(C (18*k) + C (8*b)*X)^2 := fit
  have mr : 18*k + 8*b*d = 0 := by
    dsimp only [k,d,quadraticDoubleOrdinate]
    linear_combination (60 : K)*hb
  have lr : 216*k + 104*b*d = -18*k := by
    linear_combination (13 : K)*mr
  have shift (u v : K) : (C u + C v*X : K[X]).taylor d = C (u+v*d) + C v*X := by
    simp only [taylor_apply,mul_comp,C_comp,X_comp,map_add,map_mul]
    ring
  have l := shift (216*k) (104*b)
  have m := shift (18*k) (8*b)
  rw [lr] at l
  rw [mr,map_zero,zero_add] at m
  have shifted : C s*(F.taylor d) = C (A^3)*(C (-18*k) + C (104*b)*X)*(C (8*b)*X)^2 := by
    have e := congrArg (fun P : K[X] => P.taylor d) h
    simpa only [taylor_mul,taylor_C,taylor_pow,l,m] using e
  let c := A^3*(-18*k)*(8*b)^2
  let L : K[X] := C c + C (A^3*(104*b)*(8*b)^2)*X
  have scaled : C s*(F.taylor d) = X^2*L := by
    rw [shifted]
    simp only [L,c,map_mul,map_pow]
    ring
  have dv : (X : K[X])^2 ∣ F.taylor d := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    have e := X_pow_dvd_iff.mp (show (X : K[X])^2 ∣ C s*(F.taylor d) from ⟨L,scaled⟩) i hi
    rw [coeff_C_mul] at e
    exact (mul_eq_zero.mp e).resolve_left hs
  have cl : s*(F.taylor d).coeff 2 = c := by
    calc
      _ = (C s*(F.taylor d)).coeff 2 := (coeff_C_mul _).symm
      _ = L.coeff 0 := by
        rw [scaled]
        exact coeff_X_pow_mul L 2 0
      _ = _ := by simp only [L,coeff_add,coeff_C_zero,coeff_mul_X_zero,add_zero]
  have liveA : A ≠ 0 := by
    intro bad
    have z : C s*F = 0 := by
      rw [h,bad]
      simp
    have fz := (mul_eq_zero.mp z).resolve_left (C_ne_zero.mpr hs)
    exact simple (by rw [fz,derivative_zero,eval_zero])
  have liveK : k ≠ 0 := by
    intro bad
    have z : k*(-10+6*b) = (-8 : K) := by
      dsimp only [k]
      linear_combination (-36 : K)*hb
    rw [bad,zero_mul] at z
    norm_num at z
  have liveB : b ≠ 0 := by
    intro bad
    rw [bad] at hb
    norm_num at hb
  have liveC : c ≠ 0 := mul_ne_zero
    (mul_ne_zero (pow_ne_zero 3 liveA) (mul_ne_zero (by norm_num) liveK))
    (pow_ne_zero 2 (mul_ne_zero (by norm_num) liveB))
  refine ⟨dv,cl,?_⟩
  intro z
  change (F.taylor d).coeff 2 = 0 at z
  exact liveC (by simpa only [z,mul_zero] using cl.symm)

theorem actual_quadratic_double_clock_face (a b : K) (ha : a ^ 2 = 2) (hb : b ^ 2 = 3) :
    ∃ F : (K[X])[X], quadraticClockChart a b = C ((X : K[X])^3)*F ∧
      (X : K[X])^2 ∣ (F.map (evalRingHom (0 : K))).taylor (quadraticDoubleOrdinate b) ∧
      (2 : K)^24*((F.map (evalRingHom (0 : K))).taylor (quadraticDoubleOrdinate b)).coeff 2 =
        (quadraticCrossFirst (1+a))^3*(-18*(-10-6*b))*(8*b)^2 ∧
      ((F.map (evalRingHom (0 : K))).taylor (quadraticDoubleOrdinate b)).coeff 2 ≠ 0 := by
  obtain ⟨F,form,face,_,simple⟩ := actual_quadratic_clock_crossed_face a b ha hb
  exact ⟨F,form,quadratic_double_shifted_residue _ _ b hb simple face⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
