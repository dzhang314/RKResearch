module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ResidueCubicModel
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38MonicScaleRead

@[expose] public section

/-! Tiny scalar reads in the oriented cubic model. These
decisions do not reduce any Taylor path or moment window. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open MonicCoefficientModel
open VerticalCenter1Model (centerOneCubic)

local instance : Fact (1<1031) := ⟨by decide⟩

def i38CubicD : I38ResidueCubic := i38CubicPack i38ResidueReplayD

theorem i38_cubic_D_checked :
    i38CubicD= -i38CubicA^4*centerOneA01ResidueValue i38CubicA := by decide

theorem i38_cubic_G_zero_checked :
    i38CubicPack (i38ResidueReplayG.getD 0 (0,0,0))=i38CubicA := by decide

theorem i38_cubic_head_inverse_checked :
    i38CubicPack i38ResidueReplayHead*i38CubicPack i38ResidueReplayHeadInverse=1 := by decide

variable {R S : Type*} [CommRing R] [IsDomain R] [CharZero R] [CommRing S] [IsDomain S]

theorem i38_cubic_map_D (f : R→+*S) (a u : R) (live : f a≠0)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0)
    (hp : (1031:S)=0) (orientation : f u=559)
    (root : centerOneCubic (559:S) (f a)=0) :
    i38CubicMap (f a) hp root i38CubicD=f (i38MonicScale a u) := by
  let ϕ:=i38CubicMap (f a) hp root
  have a' : ϕ i38CubicA=f a := i38_cubic_map_a (f a) hp root
  have e:=congrArg ϕ i38_cubic_D_checked
  have c : ϕ (centerOneA01ResidueValue i38CubicA)=centerOneA01ResidueValue (f a) := by
    simp only [centerOneA01ResidueValue,map_add,map_mul,map_pow,map_ofNat,a']
  rw [map_mul,map_neg,map_pow,a',c] at e
  exact e.trans (i38_monic_scale_oriented_read f a u live clean cubic hp orientation).symm

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
