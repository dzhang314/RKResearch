module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockSkew
import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticCrossHeads
import Mathlib.Tactic.Ring

@[expose] public section

/-! The tested clock skew loses one time slot on the right.
No second-order right kernel needs to enter the projected
next face, and only the constant physical guard survives. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial SmallProjectiveCubicCut
open ArchiveQ0.ExteriorPencil (Kernels Y)
open ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns (mapColumn Y_map)

variable {K : Type*} [Field K]

private theorem double_left_skew_constant_zero (U : K[X]) (q : Kernels K[X]) :
    (X:K[X]) ∣ quadraticDoubleClockSkew (Y (X:K[X]) (W X U) q) := by
  let e := evalRingHom (0:K)
  apply X_dvd_iff.mpr
  rw [coeff_zero_eq_eval_zero]
  change e (quadraticDoubleClockSkew (Y (X:K[X]) (W X U) q))=0
  rw [quadratic_double_skew_map,Y_map,show e (X:K[X])=0 from eval_X,quadratic_W_head,
    Y_scale_left,quadratic_double_skew_scale,quadratic_double_clock_skew_E23]
  simp

/-- Changing the right crossed kernel by t² does not alter
the stock skew through time degree two. This uses the actual
left W head, not a generic vanishing of the clock component. -/
theorem quadratic_double_second_skew_congr (U : K[X]) (q q' : Kernels K[X])
    (fit : ∀ i j,(X:K[X])^2 ∣ q i j-q' i j) :
    (quadraticDoubleClockSkew (Y (X:K[X]) (W X U) q)).coeff 2 =
      (quadraticDoubleClockSkew (Y (X:K[X]) (W X U) q')).coeff 2 := by
  classical
  choose Q hQ using fit
  have h : subKernel q q'=scaleKernel ((X:K[X])^2) Q := by
    funext i j
    exact hQ i j
  let t : K[X] := X
  let w := W t U
  have eq : quadraticDoubleClockSkew (Y t w q)-quadraticDoubleClockSkew (Y t w q') =
      t^2*quadraticDoubleClockSkew (Y t w Q) := by
    calc
      _ = quadraticDoubleClockSkew (subColumn (Y t w q) (Y t w q')) := by
        simp only [quadraticDoubleClockSkew,subColumn]
        ring
      _ = quadraticDoubleClockSkew (Y t w (subKernel q q')) := by rw [Y_sub_right]
      _ = _ := by rw [h,Y_scale_right,quadratic_double_skew_scale]
  have d : t^3 ∣ quadraticDoubleClockSkew (Y t w q)-quadraticDoubleClockSkew (Y t w q') := by
    rw [eq,show t^3=t^2*t from pow_succ t 2]
    exact mul_dvd_mul_left _ (double_left_skew_constant_zero U Q)
  have z := X_pow_dvd_iff.mp d 2 (by decide)
  rw [coeff_sub] at z
  exact sub_eq_zero.mp z

theorem quadratic_double_second_gate_scale_read (A S G : K[X])
    (identity : A*S=(X:K[X])^3*G) (fit : (X:K[X])^5 ∣ S) :
    A.coeff 0*S.coeff 5=G.coeff 2 := by
  obtain ⟨U,hU⟩ := fit
  have a : (X:K[X])^3*((X:K[X])^2*(A*U))=(X:K[X])^3*G := by
    calc
      _ = A*S := by
        rw [hU,show (X:K[X])^5=(X:K[X])^3*(X:K[X])^2 from pow_add _ 3 2]
        ring
      _ = _ := identity
  have g : (X:K[X])^2*(A*U)=G := mul_left_cancel₀ (pow_ne_zero 3 X_ne_zero) a
  have s : S.coeff 5=U.coeff 0 := by rw [hU]; exact coeff_X_pow_mul U 5 0
  have c : ((X:K[X])^2*(A*U)).coeff 2=(A*U).coeff 0 := coeff_X_pow_mul (A*U) 2 0
  rw [s,←g,c,mul_coeff_zero]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
