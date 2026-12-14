module

public import AuditQuadraticFitM
public import AuditQuadraticFitAJoin
public import AuditCenteredTriple
import all AuditCubicReadoutsJoin
import all AuditSDIRK8CenteredMomentSemantic
import all AuditSDIRK8CondensedCubic
import all AuditSDIRK8DecoderPivot
import all AuditSDIRK8LegacyL
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

public section

namespace RKResearch.Certified.SDIRK8ACWordWitness.QuadraticFit

open IntegerPolyRootReplay
open IntegerPolyRootReplay.RationalResidue (qEval denominator_ne_zero)
open ConstructorInternal (clocks vecAt factorHeads)
open CubicCoeffGate (d v kt)
open CenteredF (headCenter)
open CondensedCubic (headScale vanishing)
open IntegerGuard (D)

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

section
variable {K : Type*} [CommRing K] {y : K}

private theorem reversePair (a b s : K) :
    (a-s)*(b-s) = (s-a)*(s-b) := by ring

private theorem liftTriple (s a b c x y z : K) :
    x*(a*((s-b)*(s-c))-(s-a)*(s-b)*(c-s)) +
    y*(b*((s-a)*(s-c))-(s-a)*(s-b)*(c-s)) +
    z*(c*((s-a)*(s-b))-(s-a)*(s-b)*(c-s)) =
    s*(x*((s-b)*(s-c)) + y*((s-a)*(s-c)) + z*((s-a)*(s-b))) := by ring

theorem read_weightedM (root : eval P y = 0) :
    Packing.read y weightedM = (headCenter y 4)^2 * t y ((headCenter y 4)^2) := by
  have hs : Packing.read y sqM = (headCenter y 4)^2 := by
    rw [sqM, CubicCoeffGate.read_v]
    exact CenteredF.eval_mSquare root
  have hp : Packing.read y pairM =
      (Packing.read y sqM - Packing.read y S0)*(Packing.read y sqM - Packing.read y S1) := by
    simp only [pairM, sqM, CubicCoeffGate.read_v, PrimitiveMArm.eval_pair root,
      PrimitiveMArm.fixed_read, read_S0, read_S1]
    exact reversePair _ _ _
  have ht : Packing.read y triM =
      Packing.read y pairM * (Packing.read y S2 - Packing.read y sqM) := by
    simp only [triM, pairM, sqM, CubicCoeffGate.read_v, PrimitiveMArm.eval_triple root,
      PrimitiveMArm.fixed_read, read_S2]
  rw [← hs]
  change Packing.read y c0 * (Packing.read y S0 * Packing.read y (X0 sqM pairM) -
      Packing.read y triM) +
    Packing.read y c1 * (Packing.read y S1 * Packing.read y (X1 sqM pairM) -
      Packing.read y triM) +
    Packing.read y c2 * (Packing.read y S2 * Packing.read y pairM -
      Packing.read y triM) = _
  rw [read_X0 hp, read_X1 hp, ht, hp, t]
  exact liftTriple _ _ _ _ _ _ _

theorem gateM_read (root : eval P y = 0) :
    5 * CondensedK.clearedK.read y * qM.read y * ((headCenter y 4)^2 *
      t y ((headCenter y 4)^2)) =
    16 * (vm : K) * Packing.read y G * eval u4.residue y * eval u5.residue y := by
  have ok := eval_Fm root
  change ((5 : Int) : K) * Packing.read y (v kt) * Packing.read y (v qM) *
    Packing.read y weightedM - ((16*vm : Int) : K) * Packing.read y G *
    eval u4.residue y * eval u5.residue y = 0 at ok
  simp only [Int.cast_mul, Int.cast_ofNat, CubicCoeffGate.read_v, read_weightedM root] at ok
  exact sub_eq_zero.mp ok

end

section
variable {K : Type*} [Field K] [CharZero K] {y : K}

private theorem scale_factor {L : Type*} [CommRing L] (D H x : L) :
    29160*H*D^6*x = 90*D^2*(324*D^4*x)*H := by ring

theorem R_eq (root : eval P y = 0) :
    R y = 90*(D : K)^2 * CondensedK.clearedK.read y * headScale K := by
  have hk : CondensedK.clearedK.read y = 324*(D : K)^4*
      (qEval ConstructorInternal.ell y * vanishing 1 (qEval aSeed y)) := by
    simpa only [vanishing, mul_one] using CondensedK.eval_clearedK root
  rw [hk]
  exact scale_factor _ _ _

/-- Both factors come from the existing reciprocal slots. -/
theorem R_ne_zero (root : eval P y = 0) : R y ≠ 0 := by
  have hd : (D : K) ≠ 0 := D_ne_zero
  have hl : (IntegerGuard.Dlambda : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (denominator_ne_zero lambdaSeed)
  have hv : vanishing 1 (qEval aSeed y) ≠ 0 := by
    intro hz
    simp only [vanishing, mul_one] at hz
    have h := delta_slot_mul root
    rw [LegacyRead.eval_legacy_delta_factored root, hz, mul_zero, mul_zero] at h
    exact zero_ne_one h
  have hh : headScale K ≠ 0 := by
    unfold headScale
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero 8 (by norm_num))) hl) hd
  unfold R
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hh) (pow_ne_zero 6 hd))
    (mul_ne_zero (ell_ne_zero root) hv)

-- This cancellation is the only cancellation in the M transport.
private theorem restoreM {L : Type*} [Field L]
    {D d H k W Q G R l p q T γ vm C4 C5 a b : L}
    (hd : D = 13*d) (hr : R = 90*D^2*k*H) (hn : R ≠ 0) (hl : W*Q = H*l)
    (hs : γ*vm = d^3*C4*C5) (h4 : C4*a = R*p) (h5 : C5*b = R*q)
    (hg : 5*k*Q*(W^2*T) = 16*vm*G*a*b) :
    (2*156^2*d^5*G)*R*(p*q) = γ*W*l*T := by
  apply mul_left_cancel₀ hn
  calc
    _ = (2*156^2*d^5*G)*(R*p)*(R*q) := by ring
    _ = 288*D^2*G*a*b*(d^3*C4*C5) := by rw [← h4, ← h5, hd]; ring
    _ = 18*D^2*γ*(16*vm*G*a*b) := by rw [← hs]; ring
    _ = 90*D^2*k*γ*W*T*(W*Q) := by rw [← hg]; ring
    _ = _ := by rw [hl, hr]; ring

theorem pointM (root : eval P y = 0) :
    J y * R y * ((selectedDefectNumerator y).eval (qEval (vecAt clocks 4) y) *
      (selectedDefectNumerator y).eval (qEval (vecAt clocks 5) y)) =
    (γ : K) * headCenter y 4 * qEval (vecAt factorHeads.2 4) y *
      t y ((headCenter y 4)^2) := by
  have hs : (γ : K)*(vm : K) = (d : K)^3*(u4.content : K)*(u5.content : K) := by
    simpa only [Int.cast_pow, Int.cast_mul] using congrArg (fun n : Int => (n : K)) scaleM
  have h4 : (u4.content : K)*eval u4.residue y =
      R y * (selectedDefectNumerator y).eval (qEval (vecAt clocks 4) y) := by
    rw [← eval_scale]
    exact CubicCoeffGate.slot4 root
  have h5 : (u5.content : K)*eval u5.residue y =
      R y * (selectedDefectNumerator y).eval (qEval (vecAt clocks 5) y) := by
    rw [← eval_scale]
    exact CubicCoeffGate.slot5 root
  have hl : headCenter y 4 * qM.read y = headScale K * qEval (vecAt factorHeads.2 4) y :=
    CondensedCubic.eval_headL root 4
  exact restoreM CubicCoeffGate.D_scale (R_eq root) (R_ne_zero root) hl hs h4 h5
    (gateM_read root)

#print axioms pointM
end
end RKResearch.Certified.SDIRK8ACWordWitness.QuadraticFit
