module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2RearWFirst
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ProjectedFourthPeel
import Mathlib.Tactic.FinCases

@[expose] public section

/-! For the projected W tangent only a single a-coordinate is read.
No cofactor is inverted. The compact scalar has 6×3 pairs and is
identified with the literal first coefficient at a cubic root. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
open Polynomial SmallProjectiveCubicCut ArchiveQ0 ArchiveQ0.FrontSlot
open ArchiveQ0.ExteriorPencil ArchiveQ0.ExteriorPencil.NormalizedColumns
open ArchiveQ0.ExteriorPencil.ConstantColumns ArchiveQ0.ExteriorPencil.ReducedDeck
open VerticalCenter2Model VerticalCenter2Projected VerticalCenter2Cross

variable {R S : Type*} [CommRing R] [CommRing S]

def projectedWKernel (g u r₂ r₃ : R) : Kernels R :=
  reducedFrontWedge g u ![r₂,r₃,0,0]

def projectedWValueA (g u r₂ r₃ : R) : R :=
  let m:=wordBasis g [none]
  let k:=projectedWKernel g u r₂ r₃
  ExteriorPencil.contract (fun i j=>k i j*(
    wedge (m i) (m j) 0 2*(96*g^3)+wedge (m i) (m j) 0 3*(-16*g^2)+
      wedge (m i) (m j) 1 2*(16*g^2)))

theorem projected_W_value_a_exact (g u r₂ r₃ : R) :
    projectedWValueA g u r₂ r₃=(Y g (projectedWKernel g u r₂ r₃) (rearWCore g)).a := by
  simp [projectedWValueA,Y,exteriorValue,pairPush,ExteriorPencil.contract,rearWCore]

private theorem projected_kernel_map (f : R→+*S) (g u r₂ r₃ : R) :
    mapKernel f (projectedWKernel g u r₂ r₃)=projectedWKernel (f g) (f u) (f r₂) (f r₃) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [projectedWKernel,reducedFrontWedge,mapKernel,subKernel,scaleKernel,
      J,W,view,wedge,baseHop,reducedClock,rearHead,rearHop,a0,a1,a2,map_ofNat]

private theorem rear_core_map (f : R→+*S) (g : R) :
    mapKernel f (rearWCore g)=rearWCore (f g) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [rearWCore,mapKernel,map_ofNat]

theorem projected_W_value_a_map (f : R→+*S) (g u r₂ r₃ : R) :
    f (projectedWValueA g u r₂ r₃)=projectedWValueA (f g) (f u) (f r₂) (f r₃) := by
  have e:=congrArg (fun c : Segre.Col S=>c.a)
    (Y_map f g (projectedWKernel g u r₂ r₃) (rearWCore g))
  simpa only [projected_W_value_a_exact,mapColumn,projected_kernel_map,rear_core_map] using e

/-- At the literal cubic, the 4W term has zero projected polar a.
This is the V derivative with g and the entire projected front
kernel frozen, not the total derivative of a cofactor path. -/
theorem actual_projected_W_coeff_a (g u : R) (clean : u^2=1+2*u)
    (root : centerTwoCubic u g=0) :
    let r:=archiveRawNormalizedR g u (2:R)
    let k:=projectedWKernel g u (r 2) (r 3)
    ((Y (C g) (mapKernel C k) (W (C g) (rearVPoly R))).a).coeff 1=
      projectedWValueA g u (r 2) (r 3) := by
  let r:=archiveRawNormalizedR g u (2:R)
  let k:=projectedWKernel g u (r 2) (r 3)
  obtain ⟨p0,p1⟩:=exact_clean_raw_R01_zero_on_cubic u g clean root
  have z0 : r 0=0 := p0
  have z1 : r 1=0 := p1
  have z : (Y g k (W g (2:R))).a=0 := by
    have e : (Y g k (W g (2:R))).a=
        r 0*(normalized g u (2:R) 0).a+r 1*(normalized g u (2:R) 1).a :=
      (projected_fourth_polars g u (2:R)).1
    simpa only [z0,z1,zero_mul,add_zero] using e
  change ((Y (C g) (mapKernel C k) (W (C g) (rearVPoly R))).a).coeff 1=_
  rw [fixed_front_W_v_coeff_a,z,mul_zero,add_zero]
  exact (projected_W_value_a_exact g u (r 2) (r 3)).symm

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
