module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0BareFourthCube
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRawReducedMap
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2Row0Read
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Read the signed cubic fourth-pair correction under a ring
map. Scaling acts linearly on the two quotient entries and keeps
the separate correction scalar explicit. No determinant or
coefficient is computed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Deck
open SmallProjectiveCubicCut ArchiveQ0 ArchiveQ0.FrontSlot
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns ArchiveQ0.ExteriorPencil.ReducedDeck
open VerticalCenter0Peel
open VerticalCenter2Projected (skew)
open VerticalCenter2Row0 (row_pair_eq)

variable {R S : Type*} [CommRing R] [CommRing S]

def centerZeroFourthCorrection (g u v r s : R) : R :=
  let T:=wordBasis g [none]
  let K:=reducedFrontWedge g u ![r,s,0,0]
  skew K (push T (rearHop g v)) (centerZeroFourthCubicStencil g v T)

def centerZeroFourthWithScale (g u v B n₀ n₁ : R) : Pair R :=
  let c:=normalized g u v
  let r:=archiveRawNormalizedR g u v
  let z:=n₀*(c 0).a+n₁*(c 1).a
  let y:=n₀*(c 0).b+n₁*(c 1).b
  ⟨(1-5*g+g*v)*z-g^2*y+B*centerZeroFourthCorrection g u v (r 2) (r 3),z⟩

private theorem center_zero_push_map (f : R→+*S) (T : Kernels R) (p : Vectors R) :
    (fun i=>f (push T p i))=push (mapKernel f T) (fun i=>f (p i)) := by
  funext i
  simp only [push,dotFour,mapKernel,map_add,map_mul]

private theorem center_zero_skew_map (f : R→+*S) (K : Kernels R) (p q : Vectors R) :
    f (skew K p q)=skew (mapKernel f K) (fun i=>f (p i)) (fun i=>f (q i)) := by
  simp only [skew,ExteriorPencil.contract,mapKernel,wedge,map_add,map_sub,map_mul]

theorem center_zero_fourth_correction_map (f : R→+*S) (g u v r s : R) :
    f (centerZeroFourthCorrection g u v r s)=
      centerZeroFourthCorrection (f g) (f u) (f v) (f r) (f s) := by
  let T:=wordBasis g [none]
  let T':=wordBasis (f g) [none]
  let K:=reducedFrontWedge g u ![r,s,0,0]
  let K':=reducedFrontWedge (f g) (f u) ![f r,f s,0,0]
  have tm : mapKernel f T=T' := by
    funext i j
    exact wordBasis_map f g [none] i j
  have km : mapKernel f K=K' := by
    change mapKernel f (reducedFrontWedge g u ![r,s,0,0])=_
    have vm : (fun j=>f ((![r,s,0,0] : Fin 4→R) j))=(![f r,f s,0,0] : Fin 4→S) := by
      funext j
      fin_cases j <;> simp
    rw [reduced_front_wedge_map,vm]
  have sm : (fun i=>f (centerZeroFourthCubicStencil g v T i))=
      centerZeroFourthCubicStencil (f g) (f v) T' := by
    funext i
    have wt (j : Fin 4) : f (T i j)=T' i j := wordBasis_map f g [none] i j
    simp only [centerZeroFourthCubicStencil,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat,map_one,wt]
  change f (skew K (push T (rearHop g v)) (centerZeroFourthCubicStencil g v T))=
    skew K' (push T' (rearHop (f g) (f v))) (centerZeroFourthCubicStencil (f g) (f v) T')
  rw [center_zero_skew_map,km,center_zero_push_map,tm,hop_vector_map,sm]

private theorem center_zero_fourth_with_scale_map (f : R→+*S) (g u v B n₀ n₁ : R) :
    archiveMapPair f (centerZeroFourthWithScale g u v B n₀ n₁)=
      centerZeroFourthWithScale (f g) (f u) (f v) (f B) (f n₀) (f n₁) := by
  have ca (i : Fin 4) : f ((normalized g u v i).a)=(normalized (f g) (f u) (f v) i).a :=
    congrArg (fun p : Segre.Col S=>p.a) (normalized_map f g u v i)
  have cb (i : Fin 4) : f ((normalized g u v i).b)=(normalized (f g) (f u) (f v) i).b :=
    congrArg (fun p : Segre.Col S=>p.b) (normalized_map f g u v i)
  simp only [centerZeroFourthWithScale,archiveMapPair,map_add,map_sub,map_mul,map_pow,
    map_ofNat,map_one,ca,cb,center_zero_fourth_correction_map,archive_raw_normalized_R_map]

theorem center_zero_fourth_bare_scaled (g u v B h₀ h₁ : R) :
    archiveScalePair B (centerZeroFourthCubicHead g u v h₀ h₁)=
      centerZeroFourthWithScale g u v B (B*h₀) (B*h₁) := by
  apply row_pair_eq
  · simp only [archiveScalePair,centerZeroFourthCubicHead,centerZeroFourthWithScale,
      centerZeroFourthCorrection]
    ring
  · simp only [archiveScalePair,centerZeroFourthCubicHead,centerZeroFourthWithScale]
    ring

private theorem center_zero_fourth_bare_as_one (g u v h₀ h₁ : R) :
    centerZeroFourthCubicHead g u v h₀ h₁=centerZeroFourthWithScale g u v 1 h₀ h₁ := by
  simpa only [archiveScalePair,one_mul] using center_zero_fourth_bare_scaled g u v (1:R) h₀ h₁

theorem center_zero_fourth_cubic_head_map (f : R→+*S) (g u v h₀ h₁ : R) :
    archiveMapPair f (centerZeroFourthCubicHead g u v h₀ h₁)=
      centerZeroFourthCubicHead (f g) (f u) (f v) (f h₀) (f h₁) := by
  rw [center_zero_fourth_bare_as_one g u v h₀ h₁,center_zero_fourth_with_scale_map,map_one]
  exact (center_zero_fourth_bare_as_one (f g) (f u) (f v) (f h₀) (f h₁)).symm

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Deck
