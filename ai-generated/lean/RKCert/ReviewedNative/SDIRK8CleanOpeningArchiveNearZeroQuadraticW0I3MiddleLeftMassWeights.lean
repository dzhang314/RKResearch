module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3MiddleLeftMass
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3MiddleLeftWeights
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3MiddleLeftWeights
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section

/-! One shared strict–mass weight bank for the left z
coordinate. Both vectors have degree at most three in time;
no clock-weight data or numerical check is repeated. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open ArchiveQ0 (wedge)
open IntegerPolyRootReplay (ZP eval)

def quadraticI3OmegaLeftMassWeightTape (i : Fin 6) : QuadraticI3OmegaTape :=
  let k:=(quadraticC2Pair i).1
  let l:=(quadraticC2Pair i).2
  quadraticI3OmSub
    (quadraticI3OmMul (quadraticI3OmegaFrontMomentTape k 2) (quadraticI3OmegaFrontMomentTape l 1))
    (quadraticI3OmMul (quadraticI3OmegaFrontMomentTape l 2) (quadraticI3OmegaFrontMomentTape k 1))

def QuadraticI3LeftMassWeightListFit (w : Fin 6→Fin 2→ZP) (i : Fin 6) : Prop :=
  (w i 0,w i 1)=quadraticI3OmegaLeftMassWeightTape i

def QuadraticI3LeftMassWeightFit {R : Type*} [CommRing R] (t u z : R) (w : Fin 6→Fin 2→ZP) : Prop :=
  ∀ i : Fin 6,eval (w i 0) t+(z^3-9*z)*eval (w i 1) t=
    quadraticI3LeftMassWeight t u (quadraticC2Pair i).1 (quadraticC2Pair i).2

theorem quadratic_I3_left_mass_weight_fit_of_lists {R : Type*} [CommRing R]
    (t a z : R) (ha : a^2=2) (homega : z^3-9*z=2*a)
    (w : Fin 6→Fin 2→ZP) (checked : ∀ i : Fin 6,QuadraticI3LeftMassWeightListFit w i) :
    QuadraticI3LeftMassWeightFit t (1+a) z w := by
  let o:=z^3-9*z
  have h : QuadraticI3OmegaHeadsFit (1+a) o := quadratic_I3_left_heads_at_radical a z ha homega
  have ho : o^2=8 := by
    change (z^3-9*z)^2=8
    rw [homega]
    linear_combination 4*ha
  intro i
  change quadraticI3OmRead t o (w i 0,w i 1)=
    quadraticI3LeftMassWeight t (1+a) (quadraticC2Pair i).1 (quadraticC2Pair i).2
  rw [show (w i 0,w i 1)=quadraticI3OmegaLeftMassWeightTape i from checked i]
  simp only [quadraticI3OmegaLeftMassWeightTape,i3_om_sub,i3_om_mul t o ho,
    i3_om_front_moment_read t (1+a) o h,quadraticI3LeftMassWeight,wedge,quadraticI3FrontMomentVector]

section Actual
open Polynomial
open VerticalHistorical (i38JetMk)

theorem actual_quadratic_W0_I3_left_mass_weights_of_lists {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) (w : Fin 6→Fin 2→ZP)
    (checked : ∀ i : Fin 6,QuadraticI3LeftMassWeightListFit w i) :
    let m:=i38JetMk K 15
    QuadraticI3LeftMassWeightFit (m X) (m (C (1+a))) (m (C (a+b))) w := by
  let m:=i38JetMk K 15
  let f:=m.comp (C:K→+*K[X])
  have h : (a+b)^3-9*(a+b)=2*a := by
    rw [mul_comm (2:K) a]
    exact (div_eq_iff (show (2:K)≠0 by norm_num)).mp (quadratic_coordinates_read a b ha hb).1
  have hA : (f a)^2=2 := by simpa only [map_pow,map_ofNat] using congrArg f ha
  have ho : (f (a+b))^3-9*f (a+b)=2*f a := by
    simpa only [map_pow,map_sub,map_mul,map_ofNat] using congrArg f h
  change QuadraticI3LeftMassWeightFit (m X) (f (1+a)) (f (a+b)) w
  rw [map_add,map_one]
  exact quadratic_I3_left_mass_weight_fit_of_lists (m X) (f a) (f (a+b)) hA ho w checked

end Actual

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
