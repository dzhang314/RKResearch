module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38MomentPowerRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38FivePathInputs
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1A01Window
import Mathlib.Tactic.Ring

@[expose] public section

/-! A single bank of diagonal powers and four rear-scale
powers supply every literal moment coefficient, with a clipped
rear-degree loop and no expanded temporal convolution. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial
open VerticalCenter1Model (centerOneCubic)
open scoped BigOperators

variable {R : Type*} [CommRing R]

private theorem i38_affine_const (u : R) (p : ℤ×ℤ) :
    i38MomentAffineRead (C u) p=C (i38MomentAffineRead u p) := by
  simp only [i38MomentAffineRead,map_add,map_mul,map_intCast]

private theorem i38_moment_weight_term_coeff (G : R[X]) (s c : R) (r k n : ℕ) :
    (C c*(C s*X)^r*G^k).coeff n=
      if r≤n then s^r*(c*(G^k).coeff (n-r)) else 0 := by
  have e : C c*(C s*X)^r*G^k=(X:R[X])^r*(C (s^r*c)*G^k) := by
    rw [mul_pow,show (C s)^r=C (s^r) from (map_pow C s r).symm,map_mul]
    ring
  rw [e,coeff_X_pow_mul']
  by_cases h : r≤n
  · simp only [h,if_true,coeff_C_mul]
    ring
  · simp only [h,if_false]

theorem i38_separated_moment_coefficient (G : R[X]) (u s : R) (kind : MomentSlot)
    (wf wr rear front : Bool) (n : ℕ) :
    (i38SeparatedMoment G (C u) (C s*X) kind wf wr rear front).coeff n=
      ∑ r : Fin 4,if r.val≤n then s^r.val*(∑ k : Fin 8,
        i38MomentAffineRead u (i38MomentWeightInt kind wf wr rear front r k)*
          (G^k.val).coeff (n-r.val)) else 0 := by
  unfold i38SeparatedMoment
  rw [←lcoeff_apply,map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_sum]
  simp only [lcoeff_apply,i38_affine_const,i38_moment_weight_term_coeff]
  by_cases h : r.val≤n
  · simp only [h,if_true,Finset.mul_sum]
  · simp only [h,if_false,Finset.sum_const_zero]

def i38FiniteScalarSum {n : ℕ} (f : Fin n→A01Scaled) : A01Scaled :=
  a01WindowSum (fun k=>if h : k < n then f ⟨k,h⟩ else a01ScaledCast 0) n

theorem i38_finite_scalar_sum_read (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) {n : ℕ} (f : Fin n→A01Scaled) :
    a01UnitRead a u w (i38FiniteScalarSum f)=∑ j : Fin n,a01UnitRead a u w (f j) := by
  unfold i38FiniteScalarSum
  rw [a01_window_sum_read a u w inverse clean cubic]
  rw [←Fin.sum_univ_eq_sum_range
    (fun k=>a01UnitRead a u w (if h : k < n then f ⟨k,h⟩ else a01ScaledCast 0)) n]
  apply Finset.sum_congr rfl
  intro j _
  simp only [dif_pos j.isLt]

def i38MomentAffineScaled (p : ℤ×ℤ) : A01Scaled :=
  a01ScaledAdd (a01ScaledCast p.1) (a01ScaledMul (a01ScaledCast p.2) a01ScaledOpening)

private theorem i38_moment_affine_scaled_read (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0) (p : ℤ×ℤ) :
    a01UnitRead a u w (i38MomentAffineScaled p)=i38MomentAffineRead u p := by
  simp only [i38MomentAffineScaled,i38MomentAffineRead,a01_unit_read_add a u w inverse clean cubic,
    a01_unit_read_mul a u w inverse clean cubic,a01_unit_read_cast,
    a01_unit_read_of_fits a u w inverse (a01_scaled_opening_fits a u)]

def i38MomentBankWindow (Gpow : Fin 8→A01Window) (Spow : Fin 4→A01Scaled)
    (kind : MomentSlot) (wf wr rear front : Bool) : A01Window :=
  fun n=>i38FiniteScalarSum fun r : Fin 4=>
    if r.val≤n then
      a01ScaledMul (Spow r) (i38FiniteScalarSum fun k : Fin 8=>
        a01ScaledMul (i38MomentAffineScaled (i38MomentWeightInt kind wf wr rear front r k))
          (Gpow k (n-r.val)))
    else a01ScaledCast 0

theorem i38_moment_bank_window_fits (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0)
    (G : R[X]) (s : R) (Gpow : Fin 8→A01Window) (Spow : Fin 4→A01Scaled) (width : ℕ)
    (gfit : ∀k,A01WindowFits a u w width (Gpow k) (G^k.val))
    (sfit : ∀r,a01UnitRead a u w (Spow r)=s^r.val)
    (kind : MomentSlot) (wf wr rear front : Bool) :
    A01WindowFits a u w width (i38MomentBankWindow Gpow Spow kind wf wr rear front)
      (a01PairTable G (historicalWord kind) (i38StockLeg G (C u) wf)
        (i38StockLeg G (1+C s*X) wr) rear front) := by
  have cu : (C u)^2=1+2*C u := by
    simpa only [map_pow,map_add,map_one,map_mul,map_ofNat] using congrArg (C : R→+*R[X]) clean
  intro n hn
  rw [←i38_separated_moment_read G (C u) (C s*X) cu,
    i38_separated_moment_coefficient]
  unfold i38MomentBankWindow
  rw [i38_finite_scalar_sum_read a u w inverse clean cubic]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : r.val≤n
  · simp only [h,if_true,a01_unit_read_mul a u w inverse clean cubic,sfit,
      i38_finite_scalar_sum_read a u w inverse clean cubic,
      i38_moment_affine_scaled_read a u w inverse clean cubic]
    apply congrArg (fun t : R=>s^r.val*t)
    apply Finset.sum_congr rfl
    intro k _
    rw [gfit k (n-r.val) (lt_of_le_of_lt (Nat.sub_le _ _) hn)]
  · simp only [h,if_false,a01_unit_read_cast,Int.cast_zero]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
