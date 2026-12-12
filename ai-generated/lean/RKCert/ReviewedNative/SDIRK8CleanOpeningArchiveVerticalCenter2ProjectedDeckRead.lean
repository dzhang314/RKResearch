module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ProjectedWScalar
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ActualFourthTransport
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ProjectedWScalar
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRawReducedMap
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2Row0Read
import Mathlib.Tactic.Ring

@[expose] public section

/-! Compact reads of the two shared suffix slots. The third pair uses
one two-coordinate wedge at the literal center. The fourth takes
four paid normalized column coordinates, not new determinant data. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
open SmallProjectiveCubicCut ArchiveQ0 ArchiveQ0.FrontSlot
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns ArchiveQ0.ExteriorPencil.ReducedDeck
open VerticalCenter2Row0 VerticalCenter2Projected VerticalCenter2Cross

variable {R S : Type*} [CommRing R] [CommRing S]

def shortThirdPair (g u r₂ : R) : Pair R :=
  let f:=rearHop g u
  let t:=leftPush (wordBasis g [none]) f
  let z:=leftPush (wordBasis g []) f
  let x:=leftPush (wordBasis g [some 0]) f
  ⟨(64*g^4*r₂)*wedge t x 0 1,(64*g^4*r₂)*wedge t z 0 1⟩

theorem short_third_pair_read (g u r₂ : R) :
    row0P3 g u (2:R) r₂=shortThirdPair g u r₂ := by
  have w : reducedRearWedge g (2:R) (![0,0,r₂,0] : Fin 4→R)=
      scaleKernel (64*g^4*r₂) e01 := by
    funext i j
    change 0*J g (2:R) i j-r₂*W g (2:R) i j=(64*g^4*r₂)*e01 i j
    rw [W_center_two]
    simp only [scaleKernel]
    ring
  apply row_pair_eq
  · simp only [row0P3,reducedMiddle,reducedLeftRead,w,shortThirdPair,leftCross,scaleKernel]
    simp [ExteriorPencil.contract,e01,view,wedge]
    ring
  · simp only [row0P3,reducedMiddle,reducedLeftRead,w,shortThirdPair,leftCross,scaleKernel]
    simp [ExteriorPencil.contract,e01,view,wedge]
    ring

def fourthCorrection (g u v r₂ r₃ : R) : R :=
  let t:=wordBasis g [none]
  skew (projectedWKernel g u r₂ r₃) (push t (rearHop g v))
    (fun i=>(-2*g*v*(2*v-1))*t i 2+4*(v-1)^2*t i 3)

def fourthFromEntries (g u v B n₀ n₁ r₂ r₃ a₀ b₀ a₁ b₁ : R) : Pair R :=
  let z:=n₀*a₀+n₁*a₁
  let y:=n₀*b₀+n₁*b₁
  ⟨(1-3*g)*z-g^2*y-B*fourthCorrection g u v r₂ r₃,z⟩

def fourthWithScale (g u v B n₀ n₁ r₂ r₃ : R) : Pair R :=
  let c:=normalized g u v
  fourthFromEntries g u v B n₀ n₁ r₂ r₃ (c 0).a (c 0).b (c 1).a (c 1).b

theorem fourth_with_scale_read (g u v B h₀ h₁ : R) :
    let r:=archiveRawNormalizedR g u v
    archiveScalePair B (projectedFourthWitness g u v h₀ h₁)=
      fourthWithScale g u v B (B*h₀) (B*h₁) (r 2) (r 3) := by
  let r:=archiveRawNormalizedR g u v
  change archiveScalePair B (projectedFourthWitness g u v h₀ h₁)=
    fourthWithScale g u v B (B*h₀) (B*h₁) (r 2) (r 3)
  apply row_pair_eq
  · simp only [archiveScalePair,projectedFourthWitness,fourthWithScale,fourthFromEntries,
      fourthCorrection,projectedWKernel,r]
    ring
  · simp only [archiveScalePair,projectedFourthWitness,fourthWithScale,fourthFromEntries]
    ring

private theorem push_map (f : R→+*S) (t : Kernels R) (x : Vectors R) :
    (fun i=>f (push t x i))=push (mapKernel f t) (fun j=>f (x j)) := by
  funext i
  simp only [push,dotFour,mapKernel,map_add,map_mul]

private theorem skew_map (f : R→+*S) (k : Kernels R) (p q : Vectors R) :
    f (skew k p q)=skew (mapKernel f k) (fun i=>f (p i)) (fun i=>f (q i)) := by
  simp only [skew,ExteriorPencil.contract,mapKernel,wedge,map_add,map_sub,map_mul]

theorem fourth_correction_map (f : R→+*S) (g u v r₂ r₃ : R) :
    f (fourthCorrection g u v r₂ r₃)=fourthCorrection (f g) (f u) (f v) (f r₂) (f r₃) := by
  let t:=wordBasis g [none]
  let q : Vectors R:=fun i=>(-2*g*v*(2*v-1))*t i 2+4*(v-1)^2*t i 3
  have tm : mapKernel f t=wordBasis (f g) [none] := by
    funext i j
    exact wordBasis_map f g [none] i j
  have qm : (fun i=>f (q i))=
      fun i=>(-2*f g*f v*(2*f v-1))*wordBasis (f g) [none] i 2+
        4*(f v-1)^2*wordBasis (f g) [none] i 3 := by
    funext i
    have wt (j : Fin 4) : f (t i j)=wordBasis (f g) [none] i j := wordBasis_map f g [none] i j
    simp only [q,map_add,map_mul,map_sub,map_pow,map_neg,map_ofNat,map_one,wt]
  change f (skew (projectedWKernel g u r₂ r₃) (push t (rearHop g v)) q)=
    skew (projectedWKernel (f g) (f u) (f r₂) (f r₃))
      (push (wordBasis (f g) [none]) (rearHop (f g) (f v)))
      (fun i=>(-2*f g*f v*(2*f v-1))*wordBasis (f g) [none] i 2+
        4*(f v-1)^2*wordBasis (f g) [none] i 3)
  rw [skew_map,projected_kernel_map,push_map,tm,hop_vector_map,qm]

theorem fourth_with_scale_map (f : R→+*S) (g u v B n₀ n₁ r₂ r₃ : R) :
    archiveMapPair f (fourthWithScale g u v B n₀ n₁ r₂ r₃)=
      fourthWithScale (f g) (f u) (f v) (f B) (f n₀) (f n₁) (f r₂) (f r₃) := by
  have cₐ (i : Fin 4) : f ((normalized g u v i).a)=(normalized (f g) (f u) (f v) i).a :=
    congrArg (fun c : Segre.Col S=>c.a) (normalized_map f g u v i)
  have c_b (i : Fin 4) : f ((normalized g u v i).b)=(normalized (f g) (f u) (f v) i).b :=
    congrArg (fun c : Segre.Col S=>c.b) (normalized_map f g u v i)
  simp only [fourthWithScale,fourthFromEntries,archiveMapPair,map_add,map_sub,map_mul,
    map_one,map_pow,map_ofNat,cₐ,c_b,fourth_correction_map]

private theorem fourth_as_one (g u v h₀ h₁ : R) :
    projectedFourthWitness g u v h₀ h₁=
      fourthWithScale g u v 1 h₀ h₁ (archiveRawNormalizedR g u v 2) (archiveRawNormalizedR g u v 3) := by
  simpa only [archiveScalePair,one_mul] using fourth_with_scale_read g u v (1:R) h₀ h₁

/-- Physical quotient witness naturality after only ring-map
compatibility, before any residue, unit, or cubic specialization. -/
theorem projected_fourth_witness_map (f : R→+*S) (g u v h₀ h₁ : R) :
    archiveMapPair f (projectedFourthWitness g u v h₀ h₁)=
      projectedFourthWitness (f g) (f u) (f v) (f h₀) (f h₁) := by
  rw [fourth_as_one g u v h₀ h₁,fourth_with_scale_map,map_one,
    archive_raw_normalized_R_map,archive_raw_normalized_R_map]
  exact (fourth_as_one (f g) (f u) (f v) (f h₀) (f h₁)).symm

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
