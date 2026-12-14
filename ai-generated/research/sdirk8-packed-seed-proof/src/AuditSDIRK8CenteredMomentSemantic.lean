module

public import AuditSDIRK8PrimitiveFMultiplication
public import AuditSDIRK8CenteredMomentQ0
public import AuditSDIRK8CenteredMomentQ1
public import AuditSDIRK8CenteredMomentQ2
public import AuditSDIRK8CenteredMomentQ3
public import AuditSDIRK8NodalMoments
public import MArmGateSquare

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.SDIRK8ACWordWitness.CenteredF

open IntegerPolyRootReplay IntegerPolyRootReplay.ScaledResidueChain
open IntegerGuard (D ad md zd ld atClock)
open RKResearch.Certified.CenteredMoments (centeredQuarticCoeff)
open scoped BigOperators

def headCenter {K : Type*} [CommRing K] (y : K) (i : Fin 5) : K :=
  2*eval (atClock i.val) y - eval zd y

def quarticRead {K : Type*} [CommRing K] (z : K) (r : Fin 4 → K) : K :=
  ∑ k : Fin 5, ((315 / (2*k.val+1) : Nat) : K)*centeredQuarticCoeff r k*z^(2*k.val)

/-- This is the same centered moment in the already verified punctured
nodal readout, with the head stage omitted. -/
def headH {K : Type*} [CommRing K] (y : K) (i : Fin 5) : K :=
  quarticRead (eval zd y) (fun j => (headCenter y (i.succAbove j))^2)

def headQ (i : Fin 5) : Value :=
  if i.val = 0 then PrimitiveF.q0 else if i.val = 1 then PrimitiveF.q1 else
  if i.val = 2 then PrimitiveF.q2 else if i.val = 3 then PrimitiveF.q3 else PrimitiveF.q4

private theorem thirteen_num_den : (1/13 : ℚ).num = 1 ∧ (1/13 : ℚ).den = 13 := by
  decide +kernel

private theorem thirteen_dvd_D : 13 ∣ D := by
  have h := RationalResidue.denominator_dvd ([1/13] ++ aSeed ++ mSeed) (1/13) (by simp)
  rw [thirteen_num_den.2] at h
  exact h

private theorem D_read {K : Type*} [CommRing K] : (D : K) = 13*(dInt : K) := by
  have h := congrArg (fun n : Nat => (n : K)) (Nat.mul_div_cancel' thirteen_dvd_D).symm
  simpa only [dInt, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat] using h

private theorem zd_list : zd = [0, Int.ofNat (D/13)] := by
  simp only [IntegerGuard.zd, clearDen, List.map_cons, List.map_nil, Rat.num_zero,
    thirteen_num_den.1, thirteen_num_den.2, zero_mul, one_mul, Int.ofNat_eq_natCast]

private theorem eval_zd {K : Type*} [CommRing K] (y : K) : eval zd y = (dInt : K)*y := by
  rw [zd_list]
  simp only [eval, Int.cast_zero, mul_zero, add_zero, zero_add, dInt]
  exact mul_comm _ _

private theorem eval_fixedSq {K : Type*} [CommRing K] (y : K) (j : Int) :
    eval (fixedSq j) y = ((j : K)-y)^2 := by
  simp only [fixedSq, eval, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_one,
    mul_zero, add_zero]
  ring

private theorem fixed_center_sq {K : Type*} [CommRing K] (y : K) (i : Fin 5) (k : Nat)
    (hk : atClock i.val = [Int.ofNat (k*D)]) :
    (headCenter y i)^2 = (dInt : K)^2*eval (fixedSq (Int.ofNat (26*k))) y := by
  rw [headCenter, hk, eval_zd, eval_fixedSq]
  simp only [eval, Int.ofNat_eq_natCast, Nat.cast_mul, Nat.cast_ofNat,
    mul_zero, add_zero]
  rw [D_read]
  push_cast
  ring

private theorem center_sq0 {K : Type*} [CommRing K] (y : K) :
    (headCenter y 0)^2 = (dInt : K)^2*eval (fixedSq 26) y := by
  apply fixed_center_sq y 0 1
  change [Int.ofNat D] = [Int.ofNat (1*D)]
  rw [Nat.one_mul]

private theorem center_sq1 {K : Type*} [CommRing K] (y : K) :
    (headCenter y 1)^2 = (dInt : K)^2*eval (fixedSq 104) y :=
  fixed_center_sq y 1 4 rfl

private theorem center_sq2 {K : Type*} [CommRing K] (y : K) :
    (headCenter y 2)^2 = (dInt : K)^2*eval (fixedSq 182) y :=
  fixed_center_sq y 2 7 rfl

private def aSquare : Value := ⟨squareAContent, PrimitiveASquare.primitiveSquare⟩

private theorem eval_aSquare {K : Type*} [CommRing K] {y : K} (root : eval P y = 0) :
    aSquare.read y = (headCenter y 3)^2 := by
  have h : headCenter y 3 = eval CenterAProduct.centerA y := by
    change 2*eval ad y - eval zd y = eval (sub (scale 2 ad) zd) y
    simp only [eval_sub, eval_scale, Int.cast_ofNat]
  rw [h]
  exact PrimitiveASquare.eval_square root

private theorem eval_mSquare {K : Type*} [CommRing K] {y : K} (root : eval P y = 0) :
    PrimitiveMArm.squareOut.read y = (headCenter y 4)^2 := by
  have h : headCenter y 4 = eval CenterMProduct.centerM y := by
    change 2*eval md y - eval zd y = eval (sub (scale 2 md) zd) y
    simp only [eval_sub, eval_scale, Int.cast_ofNat]
  have hm := CenteredArm.square_read root PrimitiveMArm.centerLeaf PrimitiveMArm.squareRow
    PrimitiveMArm.square_checked
  rw [PrimitiveMArm.center_read y] at hm
  rw [h]
  exact hm

private theorem eval_sigma_center {K : Type*} [CommRing K] {y : K}
    (root : eval P y = 0) :
    sigmaValue.read y = (headCenter y 3)^2 + (headCenter y 4)^2 := by
  have h : sigmaValue.read y = aSquare.read y + PrimitiveMArm.squareOut.read y :=
    eval_sigma_values y
  rw [h, eval_aSquare root, eval_mSquare root]

private theorem eval_pi_center {K : Type*} [CommRing K] {y : K}
    (root : eval P y = 0) :
    piValue.read y = (headCenter y 3)^2 * (headCenter y 4)^2 := by
  have h : piValue.read y = aSquare.read y * PrimitiveMArm.squareOut.read y :=
    eval_pi_values root
  rw [h, eval_aSquare root, eval_mSquare root]

private theorem eval_one_poly {K : Type*} [CommRing K] (y : K) : eval ([1] : ZP) y = 1 := by
  simp only [eval, Int.cast_one, mul_zero, add_zero]

/-- One two-fixed-root identity covers both the fixed and moving cases. -/
private theorem quartic_two_fixed {K : Type*} [CommRing K] (y : K) (j k : Int)
    (u v : K) (r : Fin 4 → K)
    (h0 : r 0 = (dInt : K)^2 * eval (fixedSq j) y)
    (h1 : r 1 = (dInt : K)^2 * eval (fixedSq k) y)
    (h2 : r 2 = u) (h3 : r 3 = v) :
    quarticRead ((dInt : K)*y) r =
      (dInt : K)^8*eval (fixedA j k) y -
        (dInt : K)^6*(u+v)*eval (fixedB j k) y +
        (dInt : K)^4*(u*v)*eval (fixedC j k) y := by
  rw [quarticRead, Fin.sum_univ_five]
  change
    (315 : K)*(r 0*r 1*(r 2*r 3))*((dInt : K)*y)^0 +
    (105 : K)*(-((r 0+r 1)*(r 2*r 3)+(r 2+r 3)*(r 0*r 1)))*((dInt : K)*y)^2 +
    (63 : K)*(r 0*r 1+(r 0+r 1)*(r 2+r 3)+r 2*r 3)*((dInt : K)*y)^4 +
    (45 : K)*(-(r 0+r 1+(r 2+r 3)))*((dInt : K)*y)^6 +
    (35 : K)*1*((dInt : K)*y)^8 = _
  rw [h0, h1, h2, h3]
  simp only [fixedA, fixedB, fixedC, fixedPairSum, fixedPairProd, eval_add, eval_sub,
    eval_scale, eval_shift, eval_mul, eval_one_poly, Int.cast_ofNat]
  ring

private theorem movingA_reduce :
    movingA = sub (fixedA 26 104) (mul (fixedSq 182) (fixedB 26 104)) := by decide +kernel

private theorem movingB_reduce :
    movingB = sub (fixedB 26 104) (mul (fixedSq 182) (fixedC 26 104)) := by decide +kernel

private def fixedRead {K : Type*} [CommRing K] (y : K) (j k : Int) : K :=
  (dInt : K)^8*eval (fixedA j k) y -
    (dInt : K)^6*sigmaValue.read y*eval (fixedB j k) y +
    (dInt : K)^4*piValue.read y*eval (fixedC j k) y

private def movingRead {K : Type*} [CommRing K] (y : K) (v : K) : K :=
  (dInt : K)^8*eval movingA y - (dInt : K)^6*v*eval movingB y

private theorem quartic_three_fixed {K : Type*} [CommRing K] (y v : K) (r : Fin 4 → K)
    (h0 : r 0 = (dInt : K)^2*eval (fixedSq 26) y)
    (h1 : r 1 = (dInt : K)^2*eval (fixedSq 104) y)
    (h2 : r 2 = (dInt : K)^2*eval (fixedSq 182) y) (h3 : r 3 = v) :
    quarticRead ((dInt : K)*y) r = movingRead y v := by
  rw [quartic_two_fixed y 26 104 _ v r h0 h1 h2 h3]
  simp only [movingRead, movingA_reduce, movingB_reduce, eval_sub, eval_mul]
  ring

private theorem headH0 {K : Type*} [CommRing K] {y : K} (root : eval P y = 0) :
    headH y 0 = fixedRead y 104 182 := by
  rw [headH, eval_zd, fixedRead, eval_sigma_center root, eval_pi_center root]
  exact quartic_two_fixed y 104 182 ((headCenter y 3)^2) ((headCenter y 4)^2) _
    (center_sq1 y) (center_sq2 y) rfl rfl

private theorem headH1 {K : Type*} [CommRing K] {y : K} (root : eval P y = 0) :
    headH y 1 = fixedRead y 26 182 := by
  rw [headH, eval_zd, fixedRead, eval_sigma_center root, eval_pi_center root]
  exact quartic_two_fixed y 26 182 ((headCenter y 3)^2) ((headCenter y 4)^2) _
    (center_sq0 y) (center_sq2 y) rfl rfl

private theorem headH2 {K : Type*} [CommRing K] {y : K} (root : eval P y = 0) :
    headH y 2 = fixedRead y 26 104 := by
  rw [headH, eval_zd, fixedRead, eval_sigma_center root, eval_pi_center root]
  exact quartic_two_fixed y 26 104 ((headCenter y 3)^2) ((headCenter y 4)^2) _
    (center_sq0 y) (center_sq1 y) rfl rfl

private theorem headH3 {K : Type*} [CommRing K] {y : K} (root : eval P y = 0) :
    headH y 3 = movingRead y (PrimitiveMArm.squareOut.read y) := by
  rw [headH, eval_zd, eval_mSquare root]
  exact quartic_three_fixed y ((headCenter y 4)^2) _
    (center_sq0 y) (center_sq1 y) (center_sq2 y) rfl

private theorem headH4 {K : Type*} [CommRing K] {y : K} (root : eval P y = 0) :
    headH y 4 = movingRead y (aSquare.read y) := by
  rw [headH, eval_zd, eval_aSquare root]
  exact quartic_three_fixed y ((headCenter y 3)^2) _
    (center_sq0 y) (center_sq1 y) (center_sq2 y) rfl

private theorem spot_restore {K : Type*} [CommRing K] (y : K) :
    (dInt : K)^8*((spotInt : K)*eval ld y) = 80640*(D : K)^8*eval ld y := by
  rw [D_read]
  simp only [spotInt, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  ring

private theorem restore_observation {K : Type*} [CommRing K] (y : K)
    (A B C : ZP) (u v w : Value) (s t : Int)
    (hs : dInt^2*s = lambdaInt*u.content) (ht : dInt^4*t = lambdaInt*v.content)
    (paid : (lambdaInt : K)*eval A y - (s : K)*(eval u.residue y*eval B y) +
      (t : K)*(eval v.residue y*eval C y) + (spotInt : K)*eval ld y =
      (w.content : K)*eval w.residue y) :
    (dInt : K)^8*w.read y =
      (lambdaInt : K)*((dInt : K)^8*eval A y - (dInt : K)^6*u.read y*eval B y +
        (dInt : K)^4*v.read y*eval C y) + 80640*(D : K)^8*eval ld y := by
  have h : (dInt : K)^2*(s : K) = (lambdaInt : K)*(u.content : K) := by
    simpa only [Int.cast_pow, Int.cast_mul] using congrArg (fun n : Int => (n : K)) hs
  have h' : (dInt : K)^4*(t : K) = (lambdaInt : K)*(v.content : K) := by
    simpa only [Int.cast_pow, Int.cast_mul] using congrArg (fun n : Int => (n : K)) ht
  calc
    _ = (dInt : K)^8*((lambdaInt : K)*eval A y-
        (s : K)*(eval u.residue y*eval B y)+(t : K)*(eval v.residue y*eval C y)+
        (spotInt : K)*eval ld y) := by rw [Value.read, eval_scale, paid]
    _ = (lambdaInt : K)*((dInt : K)^8*eval A y-
        (dInt : K)^6*(u.content : K)*(eval u.residue y*eval B y)+
        (dInt : K)^4*(v.content : K)*(eval v.residue y*eval C y))+
        (dInt : K)^8*((spotInt : K)*eval ld y) :=
      clear_moment _ _ _ _ _ _ _ _ _ _ h h'
    _ = _ := by rw [spot_restore]; simp only [Value.read, eval_scale]; ring

private theorem restore_fixed {K : Type*} [CommRing K] {y : K}
    (root : eval P y = 0) (i : Fin 3) (paid : fixedGate i) :
    let (j,k) := fixedRoots i
    (dInt : K)^8*(PrimitiveF.observedValue (fixedObservation i)).read y =
      (lambdaInt : K)*fixedRead y j k + 80640*(D : K)^8*eval ld y := by
  cases h : fixedRoots i with
  | mk j k =>
    have he := eval_fixed_normalized root i paid
    rw [h] at he
    simpa only [fixedRead] using restore_observation y (fixedA j k) (fixedB j k) (fixedC j k)
      sigmaValue piValue (PrimitiveF.observedValue (fixedObservation i))
      OtherData.sigmaTap OtherData.piTap fixed_tap_scales_checked.1 fixed_tap_scales_checked.2 he

private theorem restore_moving {K : Type*} [CommRing K] (y : K) (u w : Value) (s : Int)
    (hs : dInt^2*s = lambdaInt*u.content)
    (paid : (lambdaInt : K)*eval movingA y - (s : K)*(eval u.residue y*eval movingB y) +
      (spotInt : K)*eval ld y = (w.content : K)*eval w.residue y) :
    (dInt : K)^8*w.read y =
      (lambdaInt : K)*movingRead y (u.read y) + 80640*(D : K)^8*eval ld y := by
  have h := restore_observation y movingA movingB [] u ⟨0,[]⟩ w s 0 hs
    (by simp) (by simpa only [Int.cast_zero, zero_mul, add_zero] using paid)
  simpa only [movingRead, Value.read, eval_scale, Int.cast_zero, zero_mul, mul_zero, add_zero] using h

/-- The checked primitive moment is the actual centered moment combination,
with its full scale restored by multiplication. No factor is canceled. -/
theorem eval_headQ {K : Type*} [CommRing K] {y : K} (root : eval P y = 0) (i : Fin 5) :
    (dInt : K)^8*(headQ i).read y =
      (lambdaInt : K)*headH y i + 80640*(D : K)^8*eval ld y := by
  fin_cases i
  · change (dInt : K)^8*PrimitiveF.q0.read y =
      (lambdaInt : K)*headH y 0 + 80640*(D : K)^8*eval ld y
    rw [headH0 root]
    exact restore_fixed root 0 q0_checked
  · change (dInt : K)^8*PrimitiveF.q1.read y =
      (lambdaInt : K)*headH y 1 + 80640*(D : K)^8*eval ld y
    rw [headH1 root]
    exact restore_fixed root 1 q1_checked
  · change (dInt : K)^8*PrimitiveF.q2.read y =
      (lambdaInt : K)*headH y 2 + 80640*(D : K)^8*eval ld y
    rw [headH2 root]
    exact restore_fixed root 2 q2_checked
  · change (dInt : K)^8*PrimitiveF.q3.read y =
      (lambdaInt : K)*headH y 3 + 80640*(D : K)^8*eval ld y
    rw [headH3 root]
    exact restore_moving y PrimitiveMArm.squareOut PrimitiveF.q3
      OtherData.movingTap q3_tap_scale_checked (eval_q3_normalized root)
  · change (dInt : K)^8*PrimitiveF.q4.read y =
      (lambdaInt : K)*headH y 4 + 80640*(D : K)^8*eval ld y
    rw [headH4 root]
    exact restore_moving y aSquare PrimitiveF.q4
      Q4Data.tap q4_tap_scale_checked (eval_q4_normalized root)

end RKResearch.Certified.SDIRK8ACWordWitness.CenteredF
