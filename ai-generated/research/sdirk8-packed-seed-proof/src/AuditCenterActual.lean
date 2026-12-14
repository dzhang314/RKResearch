module

public import AuditCenterPowers
public import AuditCenterGapRead
public import AuditSDIRK8CenterDefect
public import RKCert.ReviewedNative.SDIRK8EndLifts
import all AuditCubicReadoutsJoin
import all AuditSDIRK8LegacyL
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

public section

/-! Four scalar comparisons for the physical center. Only the existing
denominator, slot and defect readouts are used after the integer gates. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness.CenterRank

open IntegerPolyRootReplay
open IntegerPolyRootReplay.Packing (read)
open IntegerPolyRootReplay.RationalResidue (qEval denominator_dvd denominator_ne_zero)
open SDIRK8WordPackets (gapFF gapFG gapGG liftF liftG)
open CubicCoeffGate (a v kt read_v read_const D_read)
open QuadraticFit (qM u4 R R_eq R_ne_zero D_ne_zero)
open ConstructorInternal (vecAt factorHeads z)
open IntegerGuard (D)

variable {K : Type*} [Field K]
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private def ell (m : K) := 17/6*m-9
private def den (A B a m : K) := 5*A*(m-a)+B*ell m
private def num (A B a m : K) :=
  A*(m-a)*(18-15*m+2*m^2)-B*(-18+33*m-19/2*m^2+2/3*m^3)
private def tap (a m : K) := 9*(m-a)*(m-1)*(m-4)*(m-7)
private def form (A B C a m : K) :=
  25*A*(m-a)^2+10*B*(m-a)*ell m+C*(ell m)^2

private theorem form_det (A B C a m : K) (det : A*C = B^2) :
    den A B a m ^ 2 = A*form A B C a m := by
  unfold den form
  linear_combination -(ell m)^2 * det

variable [CharZero K]

private theorem align_scalar (A B a m g D r l w q u s : K)
    (hd : D ≠ 0) (hr : r ≠ 0) (hl : l ≠ 0) (hs : s ≠ 0)
    (h : 90*D^2*q*w = r*l) (hu : u = r*(l*g))
    (ok : 45*q*(24*s*D^4*w*num A B a m) -
      2*(6*s*D^2*den A B a m)*u = 0) :
    A*liftG a m g = B*liftF m g := by
  have nz : 12*s*D^2*(r*l) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs) (pow_ne_zero _ hd))
      (mul_ne_zero hr hl)
  have h0 : 12*s*D^2*(r*l)*(num A B a m-den A B a m*g) = 0 := by
    rw [hu] at ok
    calc
      _ = 12*s*D^2*((90*D^2*q*w)*num A B a m-den A B a m*(r*(l*g))) := by
        rw [h]; ring
      _ = 0 := by linear_combination ok
  have h1 := (mul_eq_zero.mp h0).resolve_left nz
  unfold den num ell at h1
  unfold liftG liftF
  linear_combination h1

private theorem pivot_scalar (A B C a m ξ D dx s : K)
    (hd : D ≠ 0) (hx : dx ≠ 0) (hs : s ≠ 0) (det : A*C = B^2)
    (ok : 16*dx*D^4*(144*s*D^4*form A B C a m) -
      9*s*(dx*ξ)*(256*D^8*(tap a m)^2) = 0) :
    den A B a m ^ 2 = ξ*A*(tap a m)^2 := by
  have nz : 2304*dx*s*D^8 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx) hs) (pow_ne_zero _ hd)
  have hh : form A B C a m = ξ*(tap a m)^2 := by
    apply mul_left_cancel₀ nz
    linear_combination ok
  rw [form_det A B C a m det, hh]
  ring

variable {y : K}

private theorem m_read (y : K) : read y m = (D : K)*qEval mSeed y :=
  LegacyRead.legacy_head_scale y 4

private theorem em_read (y : K) :
    read y Em = (D : K)*(17*qEval mSeed y-54) := by
  simp only [Em, Packing.read, m_read, read_const, Int.cast_mul, Int.cast_ofNat, D_read]
  ring

private theorem d6_read (y : K) :
    read y d6 = 6*(5040*13^7)*(D : K)^2*
      den (gapFF (qEval z y)) (gapFG (qEval z y) (qEval aSeed y)) (qEval aSeed y) (qEval mSeed y) := by
  simp only [d6, M, Packing.read, em_read, m_read, read_scaled_a, read_A, read_B,
    Int.cast_mul, Int.cast_ofNat, D_read, den, ell]
  ring

private theorem Nw_read (root : eval P y = 0) :
    read y Nw = 24*(5040*13^7)*(D : K)^4*read y W*
      num (gapFF (qEval z y)) (gapFG (qEval z y) (qEval aSeed y)) (qEval aSeed y) (qEval mSeed y) := by
  simp only [Nw, Packing.read, mHw_read root, fw_read root, read_A, read_B,
    m_read, read_scaled_a, Int.cast_mul, Int.cast_ofNat, D_read, num]
  ring

private theorem form_read (root : eval P y = 0) :
    read y quad = 144*(5040*13^7)*(D : K)^4*
      form (gapFF (qEval z y)) (gapFG (qEval z y) (qEval aSeed y))
        (gapGG (qEval z y) (qEval aSeed y)) (qEval aSeed y) (qEval mSeed y) := by
  simp only [quad, M, Packing.read, cc_read root, read_A, read_B, read_C, em_read,
    m_read, read_scaled_a, Int.cast_pow, Int.cast_mul, Int.cast_ofNat, D_read, form, ell]
  ring

private theorem T_read (root : eval P y = 0) :
    read y t2 = 256*(D : K)^8*(tap (qEval aSeed y) (qEval mSeed y))^2 := by
  rw [t2_read root, m_read, read_scaled_a, tap]
  ring

private theorem xi_read (y : K) : read y X = (dx : K)*qEval xiSeed y :=
  eval_clearDen dx xiSeed y (denominator_dvd xiSeed)

private theorem Q_read (root : eval P y = 0) :
    90*(D : K)^2*read y Lq*read y W = R y*qEval (vecAt factorHeads.2 4) y := by
  have h : read y W * qM.read y =
      CondensedCubic.headScale K * qEval (vecAt factorHeads.2 4) y := by
    rw [center_read]
    exact CondensedCubic.eval_headL root 4
  rw [Lq_read root, read_v, read_v, R_eq root]
  change 90*(D : K)^2*(CondensedK.clearedK.read y*qM.read y)*read y W = _
  calc
    _ = 90*(D : K)^2*CondensedK.clearedK.read y*(read y W*qM.read y) := by ac_rfl
    _ = _ := by rw [h]; ac_rfl

private theorem slot_read (root : eval P y = 0) :
    read y (v u4) = R y*(qEval (vecAt factorHeads.2 4) y * qEval (vecAt selectedDefect 4) y) := by
  rw [eval_center_defect_product root, read_v]
  exact CubicCoeffGate.slot4 root

private theorem actual_det (root : eval P y = 0) :
    gapFF (qEval z y)*gapGG (qEval z y) (qEval aSeed y) =
      gapFG (qEval z y) (qEval aSeed y)^2 := by
  have h := det_zero root
  simp only [det, Packing.read, read_A, read_B, read_C] at h
  have nz : ((D : K)*(5040*13^7))^2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero D_ne_zero (by norm_num))
  apply mul_left_cancel₀ nz
  linear_combination h

/-- The four residuals expected by the center-match consumer, at every
selector root in every characteristic-zero field. -/
theorem eval_center (root : eval P y = 0) :
    let A := gapFF (qEval z y)
    let B := gapFG (qEval z y) (qEval aSeed y)
    let C := gapGG (qEval z y) (qEval aSeed y)
    let a := qEval aSeed y
    let m := qEval mSeed y
    let g := qEval (vecAt selectedDefect 4) y
    A ≠ 0 ∧ A*C = B^2 ∧ A*liftG a m g = B*liftF m g ∧
    (5*A*(m-a)+B*((17/6)*m-9))^2 =
      qEval xiSeed y*A*(9*(m-a)*(m-1)*(m-4)*(m-7))^2 := by
  have hd := actual_det root
  have hs : (5040*13^7 : K) ≠ 0 := by norm_num
  refine ⟨?_, hd, ?_, ?_⟩
  · have h := A_ne root
    rw [read_A] at h
    exact right_ne_zero_of_mul h
  · have h := align_zero root
    simp only [align, Packing.read, Nw_read root, d6_read, Int.cast_ofNat] at h
    exact align_scalar _ _ _ _ _ _ _ _ _ _ _ _ D_ne_zero (R_ne_zero root)
      (eval_headL_ne_zero root 4) hs (Q_read root) (slot_read root) h
  · have h := pivot_zero root
    simp only [pivot, Packing.read, T_read root, form_read root, xi_read,
      Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.ofNat_eq_natCast,
      Int.cast_natCast, D_read] at h
    have hx : (dx : K) ≠ 0 := Nat.cast_ne_zero.mpr (denominator_ne_zero xiSeed)
    exact pivot_scalar _ _ _ _ _ _ _ _ _ D_ne_zero hx hs hd (by simpa only [mul_assoc] using h)

#print axioms eval_center
end RKResearch.Certified.SDIRK8ACWordWitness.CenterRank
