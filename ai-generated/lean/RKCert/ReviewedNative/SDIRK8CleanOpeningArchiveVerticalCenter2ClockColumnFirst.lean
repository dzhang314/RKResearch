module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2RearWFirst
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2RearWFirst
import Mathlib.Tactic.Ring

@[expose] public section

/-! The first coefficient of the literal exterior columns, with
a frozen left kernel. Only stock column linearity and exact
polynomial division by X are used; no column value is computed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
open Polynomial SmallProjectiveCubicCut ArchiveQ0.FrontSlot
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns
open _root_.RKResearch.Certified.PolynomialRankOneConstantColumns (add scale)

variable {R : Type*} [CommRing R]

def segreCoeff (p : Segre.Col R[X]) (n : ℕ) : Segre.Col R :=
  ⟨p.a.coeff n,p.b.coeff n,p.c.coeff n⟩

theorem segre_det_coeff_one (p q r : Segre.Col R[X]) :
    (Segre.det p q r).coeff 1=
      Segre.det (segreCoeff p 1) (segreCoeff q 0) (segreCoeff r 0)+
      Segre.det (segreCoeff p 0) (segreCoeff q 1) (segreCoeff r 0)+
      Segre.det (segreCoeff p 0) (segreCoeff q 0) (segreCoeff r 1) := by
  simp only [Segre.det,segreCoeff,coeff_sub,coeff_add,mul_coeff_one,mul_coeff_zero]
  ring

/-- Reuse the kernel coefficient read of RearWFirst for the three
stock word slots. No column value or absolute coefficient is computed. -/
theorem fixed_front_Y_coeff_one (g : R) (k : Kernels R) (r : Kernels R[X]) :
    segreCoeff (Y (C g) (mapKernel C k) r) 1=
      Y g k (fun i j=>(r i j).coeff 1) := by
  have w₀ : mapKernel C (wordBasis g [])=wordBasis (C g) [] := by
    funext i j
    exact wordBasis_map C g [] i j
  have w₁ : mapKernel C (wordBasis g [none])=wordBasis (C g) [none] := by
    funext i j
    exact wordBasis_map C g [none] i j
  have w₂ : mapKernel C (wordBasis g [some 0])=wordBasis (C g) [some 0] := by
    funext i j
    simpa only [mapKernel,List.map_cons,List.map_nil,Option.map_some,map_zero] using
      wordBasis_map C g [some 0] i j
  have plus (μ τ : Kernels R) :
      mapKernel C (addKernel μ τ)=addKernel (mapKernel C μ) (mapKernel C τ) := by
    funext i j
    exact map_add C (μ i j) (τ i j)
  simp only [segreCoeff,Y,exteriorPolar,coeff_sub,←w₀,←w₁,←w₂,←plus,exterior_coeff]

theorem fixed_front_W_coeff_one (g : R) (k : Kernels R) :
    segreCoeff (Y (C g) (mapKernel C k) (W (C g) (rearVPoly R))) 1=
      add (Y g k (rearWCore g)) (scale (4:R) (Y g k (W g (2:R)))) := by
  have shape : (fun i j=>(W (C g) (rearVPoly R) i j).coeff 1)=
      subKernel (rearWCore g) (scaleKernel (-(4:R)) (W g (2:R))) := by
    funext i j
    rw [rear_W_v_coeff]
    simp only [subKernel,scaleKernel]
    ring
  rw [fixed_front_Y_coeff_one,shape,Y_sub_right,Y_scale_right]
  simp only [subColumn,scale,add]
  congr 1 <;> ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
