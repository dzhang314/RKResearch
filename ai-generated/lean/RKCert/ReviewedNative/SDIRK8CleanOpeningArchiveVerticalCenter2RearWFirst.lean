module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNormalizedTableRead
public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! First V coefficient of the actual right W kernel. The diagonal
and left kernel stay constant. The sparse three-coordinate term is
kept separate from the multiple of W at the center. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
open Polynomial ArchiveQ0 ArchiveQ0.FrontSlot
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (scale)

variable {R : Type*} [CommRing R]

noncomputable def rearVPoly (R : Type*) [CommRing R] : R[X] := C (2:R)+X

/-- W'_V−4W at V=2. The only upper entries are 02,03,12. -/
def rearWCore (g : R) : Kernels R :=
  ![![0,0,96*g^3,-16*g^2],![0,0,16*g^2,0],
    ![-(96*g^3),-(16*g^2),0,0],![16*g^2,0,0,0]]

private def headSlope (g : R) : Vectors R := ![16*g^2,-12*g,2,0]
private def hopSlope (g : R) : Vectors R := ![-16*g^3,28*g^2,-14*g,2]

private theorem a_zero (g : R) :
    (a0 (C g) (rearVPoly R)).coeff 0=a0 g (2:R) ∧
      (a1 (C g) (rearVPoly R)).coeff 0=a1 g (2:R) ∧
      (a2 (rearVPoly R)).coeff 0=a2 (2:R) := by
  simp [a0,a1,a2,rearVPoly,pow_two]

private theorem a_one (g : R) :
    (a0 (C g) (rearVPoly R)).coeff 1=16*g^2 ∧
      (a1 (C g) (rearVPoly R)).coeff 1= -12*g ∧
      (a2 (rearVPoly R)).coeff 1=2 := by
  refine ⟨?_,?_,?_⟩
  · have h1 : AddMonoidAlgebra.coeff (1 : R[X]) (1:ℕ)=0 := by
      rw [Polynomial.coeff_one,ite_eq_right (by decide : (1:ℕ)≠0)]
    simp [a0,rearVPoly,pow_two,mul_coeff_one,h1]; ring
  · simp [a1,rearVPoly,mul_coeff_one]; ring
  · simp [a2,rearVPoly,pow_two,mul_coeff_one]; ring

private theorem head_zero (g : R) (i : Fin 4) :
    (rearHead (C g) (rearVPoly R) i).coeff 0=rearHead g (2:R) i := by
  obtain ⟨b0,b1,b2⟩:=a_zero g
  fin_cases i
  · exact b0
  · exact b1
  · exact b2
  · simp [rearHead]

private theorem head_one (g : R) (i : Fin 4) :
    (rearHead (C g) (rearVPoly R) i).coeff 1=headSlope g i := by
  obtain ⟨b0,b1,b2⟩:=a_one g
  fin_cases i
  · exact b0
  · exact b1
  · exact b2
  · simp [rearHead,headSlope]

private theorem hop_zero (g : R) (i : Fin 4) :
    (rearHop (C g) (rearVPoly R) i).coeff 0=rearHop g (2:R) i := by
  obtain ⟨b0,b1,b2⟩:=a_zero g
  fin_cases i
  · change (-(C g)*a0 (C g) (rearVPoly R)).coeff 0= -g*a0 g (2:R)
    rw [mul_coeff_zero,coeff_neg,coeff_C_zero,b0]
  · change (a0 (C g) (rearVPoly R)-C g*a1 (C g) (rearVPoly R)).coeff 0=
      a0 g (2:R)-g*a1 g (2:R)
    rw [coeff_sub,coeff_C_mul,b0,b1]
  · change (a1 (C g) (rearVPoly R)-C g*a2 (rearVPoly R)).coeff 0=
      a1 g (2:R)-g*a2 (2:R)
    rw [coeff_sub,coeff_C_mul,b1,b2]
  · exact b2

private theorem hop_one (g : R) (i : Fin 4) :
    (rearHop (C g) (rearVPoly R) i).coeff 1=hopSlope g i := by
  obtain ⟨b0,b1,b2⟩:=a_one g
  fin_cases i
  · change (-(C g)*a0 (C g) (rearVPoly R)).coeff 1= -16*g^3
    rw [neg_mul,coeff_neg,coeff_C_mul,b0]
    ring
  · change (a0 (C g) (rearVPoly R)-C g*a1 (C g) (rearVPoly R)).coeff 1=28*g^2
    rw [coeff_sub,coeff_C_mul,b0,b1]
    ring
  · change (a1 (C g) (rearVPoly R)-C g*a2 (rearVPoly R)).coeff 1= -14*g
    rw [coeff_sub,coeff_C_mul,b1,b2]
    ring
  · exact b2

theorem rear_W_v_coeff (g : R) (i j : Fin 4) :
    (W (C g) (rearVPoly R) i j).coeff 1=4*W g (2:R) i j+rearWCore g i j := by
  simp only [W,view,wedge,coeff_sub,mul_coeff_one,head_zero,head_one,hop_zero,hop_one]
  fin_cases i <;> fin_cases j <;>
    simp [rearHead,rearHop,headSlope,hopSlope,rearWCore,a0,a1,a2] <;> ring

private theorem pair_push_coeff (m : Kernels R) (q : Kernels R[X]) (i j : Fin 4) :
    (pairPush (mapKernel C m) q i j).coeff 1=
      pairPush m (fun k l=>(q k l).coeff 1) i j := by
  simp only [pairPush,ExteriorPencil.contract,mapKernel,wedge,←map_mul,←map_sub,
    coeff_add,coeff_C_mul]

private theorem exterior_coeff (m k : Kernels R) (q : Kernels R[X]) :
    (exteriorValue (mapKernel C m) (mapKernel C k) q).coeff 1=
      exteriorValue m k (fun i j=>(q i j).coeff 1) := by
  simp only [exteriorValue,ExteriorPencil.contract,coeff_add]
  simp only [show ∀ (i j : Fin 4), mapKernel C k i j=C (k i j) from fun _ _=>rfl,
    coeff_C_mul,pair_push_coeff]

/-- Read only the a coordinate, with the left kernel frozen. -/
theorem fixed_front_W_v_coeff_a (g : R) (k : Kernels R) :
    ((Y (C g) (mapKernel C k) (W (C g) (rearVPoly R))).a).coeff 1=
      (Y g k (rearWCore g)).a+4*(Y g k (W g (2:R))).a := by
  have word : mapKernel C (wordBasis g [none])=wordBasis (C g) [none] := by
    funext i j
    exact wordBasis_map C g [none] i j
  have first : (fun i j=>(W (C g) (rearVPoly R) i j).coeff 1)=
      subKernel (rearWCore g) (scaleKernel (-(4:R)) (W g (2:R))) := by
    funext i j
    rw [rear_W_v_coeff]
    simp only [subKernel,scaleKernel]
    ring
  change (exteriorValue (wordBasis (C g) [none]) (mapKernel C k) (W (C g) (rearVPoly R))).coeff 1=_
  rw [←word,exterior_coeff,first]
  change (Y g k (subKernel (rearWCore g) (scaleKernel (-(4:R)) (W g (2:R))))).a=_
  rw [Y_sub_right,Y_scale_right]
  simp only [subColumn,scale]
  ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
