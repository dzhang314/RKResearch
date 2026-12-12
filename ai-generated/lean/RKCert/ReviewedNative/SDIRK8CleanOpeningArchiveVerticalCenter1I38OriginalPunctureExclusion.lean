module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38ActualHeadUnit
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1ActualProductLift

@[expose] public section

/-! Exclude the original-tableau puncture in this specific
oriented center-one chart. The exact lifted cubic root is a,
not the embedded physical diagonal; only their residues agree. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
open RegularClock ShiftedWords DelayedRatio CubicReads ArchiveQ0
open VerticalCenter2Model (residue1031Hom)
open VerticalHistorical
open VerticalCenter1Sparse (centerOnePuncturedProduct)

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem actual_oriented_center_one_puncture_excluded (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i,i≠F.spine.node 0→D2 A i=0)
    (opposite : beta (F.u/g)≠0)
    (T : ValuationSubring K) (G U V : T)
    (gv : (G:K)=g) (uv : (U:K)=F.t/g) (vv : (V:K)=F.u/g)
    (gbarLive : IsLocalRing.residue T G≠0)
    (hp : (1031:IsLocalRing.ResidueField T)=0)
    (orientation : IsLocalRing.residue T U=559)
    (center : IsLocalRing.residue T V=1) : False := by
  obtain ⟨W,i,j,a,_inside,reduce,cleanW,cubic,same,live,puncture,small,
    gate,_literal,deriv,_a01,_r₀,_r₁,_first,physicalZero⟩:=
    actual_oriented_center_one_punctured_product_in_lift F o lo ng hd clean sourceOnly opposite
      T G U V gv uv vv gbarLive hp orientation center
  let ρ:=IsLocalRing.residue W
  let f:=j.comp (residue1031Hom T hp)
  have hpW : (1031:IsLocalRing.ResidueField W)=0 := by
    simpa only [map_ofNat,map_zero] using congrArg j hp
  have orientW : ρ (i U)=559 := by
    have e:=DFunLike.congr_fun reduce U
    change ρ (i U)=j (IsLocalRing.residue T U) at e
    rw [orientation,map_ofNat] at e
    exact e
  have slopeW : IsUnit (i38MonicScale a (i U)) := deriv
  have head:=i38_monic_center_one_actual_head_unit f a (i U) cleanW cubic orientW live hpW slopeW
  exact i38_monic_lift_puncture_contradiction f (i G) (i U) (i V) a cleanW cubic
    orientW live same.symm small puncture gate slopeW physicalZero head.ne_zero

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
