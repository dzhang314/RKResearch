module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ClockColumnFirst
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! At V=0 the first rear exterior coefficient is exactly
-5W - 16g e13. The proportional term is kept until the later
Laplace cancellation. This leaf checks no cubic or scalar receipt. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Head
open Polynomial ArchiveQ0 ArchiveQ0.FrontSlot
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns
open VerticalCenter2Pivot (segreCoeff fixed_front_Y_coeff_one)
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (scale)

variable {R : Type*} [CommRing R]

def zeroE13 : Kernels R := view ![0,1,0,0] ![0,0,0,1]

private theorem quad_coeff_zero (p : R[X]) : ((X:R[X])^2*p).coeff 0=0 := by
  rw [coeff_X_pow_mul',ite_eq_right (by decide : ¬ (2:ℕ)≤0)]

private theorem quad_coeff_one (p : R[X]) : ((X:R[X])^2*p).coeff 1=0 := by
  rw [coeff_X_pow_mul',ite_eq_right (by decide : ¬ (2:ℕ)≤1)]

private theorem zero_rear_taps (g : R) :
    (a0 (C g) (X:R[X])).coeff 0=0 ∧ (a0 (C g) (X:R[X])).coeff 1=0 ∧
      (a1 (C g) (X:R[X])).coeff 0=0 ∧ (a1 (C g) (X:R[X])).coeff 1= -4*g ∧
      (a2 (X:R[X])).coeff 0= -4 ∧ (a2 (X:R[X])).coeff 1=10 := by
  have p0 : a0 (C g) (X:R[X])=X^2*(2*(C g)^2*(X-1)) := by
    unfold a0
    ring
  have p1 : a1 (C g) (X:R[X])=C (-4*g)*X+X^2*(C (10*g)-C (4*g)*X) := by
    simp only [a1,map_mul,map_neg,map_ofNat]
    ring
  have p2 : a2 (X:R[X])=C (-(4:R))+C (10:R)*X+X^2*(2*X-8) := by
    simp only [a2,map_neg,map_ofNat]
    ring
  simp only [p0,p1,p2,quad_coeff_zero,quad_coeff_one,coeff_add,coeff_C_zero,
    coeff_C_succ,coeff_C_mul,coeff_X_zero,coeff_X_one,mul_zero,mul_one,zero_add,add_zero,
    eq_self,and_self]

private def zeroHeadSlope (g : R) : Vectors R := ![0,-4*g,10,0]
private def zeroHopSlope (g : R) : Vectors R := ![0,4*g^2,-14*g,10]

private theorem zero_head_const (g : R) (i : Fin 4) :
    (rearHead (C g) (X:R[X]) i).coeff 0=rearHead g (0:R) i := by
  obtain ⟨_,_,_,_,h2,_⟩:=zero_rear_taps g
  fin_cases i
  · change (a0 (C g) (X:R[X])).coeff 0=a0 g (0:R)
    simp [a0]
  · change (a1 (C g) (X:R[X])).coeff 0=a1 g (0:R)
    simp [a1]
  · change (a2 (X:R[X])).coeff 0=a2 (0:R)
    rw [h2,a2]
    ring
  · simp [rearHead]

private theorem zero_head_first (g : R) (i : Fin 4) :
    (rearHead (C g) (X:R[X]) i).coeff 1=zeroHeadSlope g i := by
  obtain ⟨_,h0,_,h1,_,h2⟩:=zero_rear_taps g
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · simp [rearHead,zeroHeadSlope]

private theorem zero_hop_const (g : R) (i : Fin 4) :
    (rearHop (C g) (X:R[X]) i).coeff 0=rearHop g (0:R) i := by
  have h0 : (a0 (C g) (X:R[X])).coeff 0=a0 g (0:R) := zero_head_const g 0
  have h1 : (a1 (C g) (X:R[X])).coeff 0=a1 g (0:R) := zero_head_const g 1
  have h2 : (a2 (X:R[X])).coeff 0=a2 (0:R) := zero_head_const g 2
  fin_cases i
  · change (-(C g)*a0 (C g) (X:R[X])).coeff 0= -g*a0 g (0:R)
    rw [mul_coeff_zero,coeff_neg,coeff_C_zero,h0]
  · change (a0 (C g) (X:R[X])-C g*a1 (C g) (X:R[X])).coeff 0=
      a0 g (0:R)-g*a1 g (0:R)
    rw [coeff_sub,coeff_C_mul,h0,h1]
  · change (a1 (C g) (X:R[X])-C g*a2 (X:R[X])).coeff 0=
      a1 g (0:R)-g*a2 (0:R)
    rw [coeff_sub,coeff_C_mul,h1,h2]
  · exact h2

private theorem zero_hop_first (g : R) (i : Fin 4) :
    (rearHop (C g) (X:R[X]) i).coeff 1=zeroHopSlope g i := by
  obtain ⟨_,h0,_,h1,_,h2⟩:=zero_rear_taps g
  fin_cases i
  · change (-(C g)*a0 (C g) (X:R[X])).coeff 1=0
    rw [neg_mul,coeff_neg,coeff_C_mul,h0,mul_zero,neg_zero]
  · change (a0 (C g) (X:R[X])-C g*a1 (C g) (X:R[X])).coeff 1=4*g^2
    rw [coeff_sub,coeff_C_mul,h0,h1]
    ring
  · change (a1 (C g) (X:R[X])-C g*a2 (X:R[X])).coeff 1= -14*g
    rw [coeff_sub,coeff_C_mul,h1,h2]
    ring
  · exact h2

theorem center_zero_rear_W_v_coeff (g : R) (i j : Fin 4) :
    (W (C g) (X:R[X]) i j).coeff 1=(-5:R)*W g (0:R) i j-16*g*zeroE13 i j := by
  simp only [W,view,wedge,coeff_sub,mul_coeff_one,
    zero_head_const,zero_head_first,zero_hop_const,zero_hop_first]
  fin_cases i <;> fin_cases j <;>
    simp [rearHead,rearHop,zeroHeadSlope,zeroHopSlope,zeroE13,view,wedge,a0,a1,a2] <;> ring

theorem center_zero_fixed_front_W_v_coeff (g : R) (k : Kernels R) :
    segreCoeff (Y (C g) (mapKernel C k) (W (C g) (X:R[X]))) 1=
      subColumn (scale (-5:R) (Y g k (W g (0:R)))) (scale (16*g) (Y g k zeroE13)) := by
  rw [fixed_front_Y_coeff_one]
  have shape : (fun i j=>(W (C g) (X:R[X]) i j).coeff 1)=
      subKernel (scaleKernel (-5:R) (W g (0:R))) (scaleKernel (16*g) zeroE13) := by
    funext i j
    exact center_zero_rear_W_v_coeff g i j
  rw [shape,Y_sub_right,Y_scale_right,Y_scale_right]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Head
