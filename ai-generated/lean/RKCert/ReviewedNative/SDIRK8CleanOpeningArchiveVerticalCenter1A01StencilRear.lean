module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ClockColumnFirst
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! First formal rear coefficient at the center one. Only the
e02 direction is new after removing four times the constant W. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open Polynomial ArchiveQ0 ArchiveQ0.ExteriorPencil
open ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns (mapKernel)
open VerticalCenter2Pivot (segreCoeff fixed_front_Y_coeff_one)
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (scale)

variable {R : Type*} [CommRing R]

def oneE02 : Kernels R := view ![1,0,0,0] ![0,0,1,0]

private theorem one_square_coeff_zero (p : R[X]) : ((X:R[X])^2*p).coeff 0=0 := by
  rw [coeff_X_pow_mul',ite_eq_right (by decide : ¬ (2:ℕ)≤0)]

private theorem one_square_coeff_one (p : R[X]) : ((X:R[X])^2*p).coeff 1=0 := by
  rw [coeff_X_pow_mul',ite_eq_right (by decide : ¬ (2:ℕ)≤1)]

private theorem one_rear_taps (g : R) :
    (a0 (C g) (X+C (1:R))).coeff 0=0 ∧ (a0 (C g) (X+C (1:R))).coeff 1=2*g^2 ∧
      (a1 (C g) (X+C (1:R))).coeff 0=2*g ∧ (a1 (C g) (X+C (1:R))).coeff 1=4*g ∧
      (a2 (X+C (1:R))).coeff 0=0 ∧ (a2 (X+C (1:R))).coeff 1=0 := by
  have p0 : a0 (C g) (X+C (1:R))=
      C (2*g^2)*X+X^2*(C (4*g^2)+C (2*g^2)*X) := by
    simp only [a0,map_one,map_mul,map_pow,map_ofNat]
    ring
  have p1 : a1 (C g) (X+C (1:R))=
      C (2*g)+C (4*g)*X+X^2*(C (-2*g)-C (4*g)*X) := by
    simp only [a1,map_one,map_mul,map_neg,map_ofNat]
    ring
  have p2 : a2 (X+C (1:R))=X^2*(2*(X-1)) := by
    simp only [a2,map_one]
    ring
  simp only [p0,p1,p2,one_square_coeff_zero,one_square_coeff_one,coeff_add,coeff_C_zero,
    coeff_C_succ,coeff_C_mul,coeff_X_zero,coeff_X_one,mul_zero,mul_one,zero_add,add_zero,
    eq_self,and_self]

private def oneHeadSlope (g : R) : Vectors R := ![2*g^2,4*g,0,0]
private def oneHopSlope (g : R) : Vectors R := ![-2*g^3,-2*g^2,4*g,0]

private theorem one_head_const (g : R) (i : Fin 4) :
    (rearHead (C g) (X+C (1:R)) i).coeff 0=rearHead g (1:R) i := by
  obtain ⟨z₀,_,z₁,_,z₂,_⟩:=one_rear_taps g
  fin_cases i
  · change (a0 (C g) (X+C (1:R))).coeff 0=a0 g 1
    simp [z₀,a0]
  · change (a1 (C g) (X+C (1:R))).coeff 0=a1 g 1
    rw [z₁]
    simp [a1] <;> ring
  · change (a2 (X+C (1:R))).coeff 0=a2 (1:R)
    simp [z₂,a2]
  · simp [rearHead]

private theorem one_head_first (g : R) (i : Fin 4) :
    (rearHead (C g) (X+C (1:R)) i).coeff 1=oneHeadSlope g i := by
  obtain ⟨_,h₀,_,h₁,_,h₂⟩:=one_rear_taps g
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · simp [rearHead,oneHeadSlope]

private theorem one_hop_const (g : R) (i : Fin 4) :
    (rearHop (C g) (X+C (1:R)) i).coeff 0=rearHop g (1:R) i := by
  have h₀ : (a0 (C g) (X+C (1:R))).coeff 0=a0 g 1 := one_head_const g 0
  have h₁ : (a1 (C g) (X+C (1:R))).coeff 0=a1 g 1 := one_head_const g 1
  have h₂ : (a2 (X+C (1:R))).coeff 0=a2 (1:R) := one_head_const g 2
  fin_cases i
  · change (-(C g)*a0 (C g) (X+C (1:R))).coeff 0= -g*a0 g 1
    rw [mul_coeff_zero,coeff_neg,coeff_C_zero,h₀]
  · change (a0 (C g) (X+C (1:R))-C g*a1 (C g) (X+C (1:R))).coeff 0=a0 g 1-g*a1 g 1
    rw [coeff_sub,coeff_C_mul,h₀,h₁]
  · change (a1 (C g) (X+C (1:R))-C g*a2 (X+C (1:R))).coeff 0=a1 g 1-g*a2 (1:R)
    rw [coeff_sub,coeff_C_mul,h₁,h₂]
  · exact h₂

private theorem one_hop_first (g : R) (i : Fin 4) :
    (rearHop (C g) (X+C (1:R)) i).coeff 1=oneHopSlope g i := by
  obtain ⟨_,h₀,_,h₁,_,h₂⟩:=one_rear_taps g
  fin_cases i
  · change (-(C g)*a0 (C g) (X+C (1:R))).coeff 1= -2*g^3
    rw [neg_mul,coeff_neg,coeff_C_mul,h₀]
    ring
  · change (a0 (C g) (X+C (1:R))-C g*a1 (C g) (X+C (1:R))).coeff 1= -2*g^2
    rw [coeff_sub,coeff_C_mul,h₀,h₁]
    ring
  · change (a1 (C g) (X+C (1:R))-C g*a2 (X+C (1:R))).coeff 1=4*g
    rw [coeff_sub,coeff_C_mul,h₁,h₂,mul_zero,sub_zero]
  · exact h₂

theorem center_one_rear_W_v_coeff (g : R) (i j : Fin 4) :
    (W (C g) (X+C (1:R)) i j).coeff 1=(4:R)*W g (1:R) i j-4*g^3*oneE02 i j := by
  simp only [W,view,wedge,coeff_sub,mul_coeff_one,
    one_head_const,one_head_first,one_hop_const,one_hop_first]
  fin_cases i <;> fin_cases j <;>
    simp [rearHead,rearHop,oneHeadSlope,oneHopSlope,oneE02,view,wedge,a0,a1,a2] <;> ring

theorem center_one_fixed_front_W_v_coeff (g : R) (k : Kernels R) :
    segreCoeff (Y (C g) (mapKernel C k) (W (C g) (X+C (1:R)))) 1=
      subColumn (scale (4:R) (Y g k (W g (1:R)))) (scale (4*g^3) (Y g k oneE02)) := by
  rw [fixed_front_Y_coeff_one]
  have shape : (fun i j=>(W (C g) (X+C (1:R)) i j).coeff 1)=
      subKernel (scaleKernel (4:R) (W g (1:R))) (scaleKernel (4*g^3) oneE02) := by
    funext i j
    exact center_one_rear_W_v_coeff g i j
  rw [shape,Y_sub_right,Y_scale_right,Y_scale_right]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
