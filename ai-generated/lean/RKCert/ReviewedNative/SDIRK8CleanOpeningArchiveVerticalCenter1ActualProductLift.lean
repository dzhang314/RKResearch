module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1ActualH1Cubic
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1FirstCongruence
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1A01OrientedUnit
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1WeightedProductPath
import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalPhysical
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2H2Link

@[expose] public section

/-! Put the original center-one omitted-three zero, genuine
puncture and diagonal gate in the same chosen valued lift.
This file does not pay an H-adic leading coefficient. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
open RegularClock ShiftedWords DelayedRatio CubicReads ArchiveQ0
open VerticalCenter1Sparse (centerOnePuncturedProduct)
open VerticalHistorical (centerOneA01 center_one_A01_unit_at_lift)
open VerticalCenter2Model (rawGate raw_gate_map rawGatePoly actual_raw_gate_zero)

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- The exact selected minor, rather than only its residue, vanishes
at the original point. The guard proves the actual puncture is nonzero. -/
theorem actual_center_one_omitted_inputs (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i,i≠F.spine.node 0→D2 A i=0)
    (opposite : beta (F.u/g)≠0)
    (T : ValuationSubring K) (G U V : T)
    (gv : (G:K)=g) (uv : (U:K)=F.t/g) (vv : (V:K)=F.u/g) :
    U^2=1+2*U ∧ rawGate G U V=0 ∧ V-1≠0 ∧
      archiveCenterMinor 1 G U V ((3:Fin 4).succAbove)=0 := by
  let pick : Fin 3→Fin 4:=(3:Fin 4).succAbove
  have guard : ratioGuard g (F.t/g) (F.u/g)≠0 :=
    (actual_clock_archived_four_minors F o lo ng hd clean sourceOnly opposite).1
  have cleanT : U^2=1+2*U := by
    have h : beta (U:K)=0 := by rwa [uv]
    apply Subtype.ext
    change (U:K)^2=1+2*(U:K)
    exact (sub_eq_zero.mp h).symm
  have gateT : rawGate G U V=0 := by
    apply Subtype.ext
    change T.subtype (rawGate G U V)=0
    rw [raw_gate_map]
    change rawGate (G:K) (U:K) (V:K)=0
    rw [gv,uv,vv]
    exact actual_raw_gate_zero F o lo ng hd guard
  have puncture : V-1≠0 := by
    intro dead
    have e : V=1 := sub_eq_zero.mp dead
    have rear : (V:K)=1 := by
      change T.subtype V=1
      rw [e,map_one]
    apply guard
    rw [←vv,rear]
    simp [ratioGuard]
  have zeroT : archiveCenterMinor 1 G U V pick=0 := by
    have twoK : IsUnit (2:K) := isUnit_iff_ne_zero.mpr two_ne_zero
    apply Subtype.ext
    change T.subtype (archiveCenterMinor 1 G U V pick)=0
    rw [archive_center_minor_map]
    change archiveCenterMinor 1 (G:K) (U:K) (V:K) pick=0
    rw [gv,uv,vv,archive_center_minor_read twoK,
      actual_vertical_quotient_minors F o lo ng hd clean sourceOnly opposite pick,mul_zero]
  exact ⟨cleanT,gateT,puncture,zeroT⟩

/-- Every premise of the later path/omitted-row comparison
applies to one and the same exact lifted root a. -/
theorem actual_oriented_center_one_punctured_product_in_lift (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i,i≠F.spine.node 0→D2 A i=0)
    (opposite : beta (F.u/g)≠0)
    (T : ValuationSubring K) (G U V : T)
    (gv : (G:K)=g) (uv : (U:K)=F.t/g) (vv : (V:K)=F.u/g)
    (gbarLive : IsLocalRing.residue T G≠0)
    (hp : (1031:IsLocalRing.ResidueField T)=0)
    (orientation : IsLocalRing.residue T U=559)
    (center : IsLocalRing.residue T V=1) :
    ∃ (W : ValuationSubring (AlgebraicClosure K)) (i : T→+*W)
      (j : IsLocalRing.ResidueField T→+*IsLocalRing.ResidueField W) (a : W),
      W.subtype.comp i=(algebraMap K (AlgebraicClosure K)).comp T.subtype ∧
      (IsLocalRing.residue W).comp i=j.comp (IsLocalRing.residue T) ∧
      (i U)^2=1+2*i U ∧ centerOneCubic (i U) a=0 ∧
      IsLocalRing.residue W a=IsLocalRing.residue W (i G) ∧
      IsLocalRing.residue W a≠0 ∧ i V-1≠0 ∧ IsLocalRing.residue W (i V-1)=0 ∧
      rawGate (i G) (i U) (i V)=0 ∧ rawGate a (i U) (1:W)=0 ∧
      IsUnit ((rawGatePoly (i U) (1:W)).derivative.eval a) ∧
      IsUnit (centerOneA01 a (i U)) ∧
      archiveRawNormalizedR a (i U) (1:W) 0=0 ∧ archiveRawNormalizedR a (i U) (1:W) 1=0 ∧
      i V-1∣i G-a ∧ centerOnePuncturedProduct (i G) (i U) (i V)=0 := by
  obtain ⟨cleanT,gateT,punctureT,zeroT⟩:=
    actual_center_one_omitted_inputs F o lo ng hd clean sourceOnly opposite T G U V gv uv vv
  obtain ⟨h1,cubicT⟩:=actual_oriented_center_one_h1_nonzero_and_cubic F o lo ng hd clean
    sourceOnly opposite T G U V gv uv vv gbarLive hp orientation center
  obtain ⟨W,i,j,a,inside,reduce,cubic,same,deriv,zero₀,zero₁,first⟩:=
    extend_center_one_gate_near T G U V hp orientation center gbarLive cleanT cubicT h1 gateT
  let ρ:=IsLocalRing.residue W
  have read (t : T) : ρ (i t)=j (IsLocalRing.residue T t) := DFunLike.congr_fun reduce t
  have cleanW : (i U)^2=1+2*i U := by
    simpa only [map_pow,map_add,map_one,map_mul,map_ofNat] using congrArg i cleanT
  have hpW : (1031:IsLocalRing.ResidueField W)=0 := by
    simpa only [map_ofNat,map_zero] using congrArg j hp
  have orientW : ρ (i U)=559 := by rw [read,orientation,map_ofNat]
  have liveW : ρ a≠0 := by
    change ρ a≠0
    rw [same,read]
    intro dead
    exact gbarLive (j.injective (dead.trans (map_zero j).symm))
  have ii : Function.Injective (W.subtype.comp i) := by
    rw [inside]
    exact (algebraMap K (AlgebraicClosure K)).injective.comp (fun x y h=>Subtype.ext h)
  have punctureW : i V-1≠0 := by
    intro dead
    apply punctureT
    apply ii
    simpa only [RingHom.comp_apply,map_sub,map_one,map_zero] using congrArg W.subtype dead
  have smallW : ρ (i V-1)=0 := by
    rw [map_sub,read V,center,map_one j,map_one ρ,sub_self]
  have gateW : rawGate (i G) (i U) (i V)=0 :=
    (raw_gate_map i G U V).symm.trans ((congrArg i gateT).trans (map_zero i))
  have literalW : rawGate a (i U) (1:W)=0 := by
    rw [raw_gate_center_one_clean_factor a (i U) cleanW,cubic,zero_mul,mul_zero]
  have zeroW : archiveCenterMinor 1 (i G) (i U) (i V) ((3:Fin 4).succAbove)=0 :=
    (archive_center_minor_map i 1 G U V _).symm.trans ((congrArg i zeroT).trans (map_zero i))
  have H0 : centerOnePuncturedProduct (i G) (i U) (i V)=0 := by
    simp only [centerOnePuncturedProduct,zeroW,mul_zero]
  exact ⟨W,i,j,a,inside,reduce,cleanW,cubic,same,liveW,punctureW,smallW,gateW,literalW,
    deriv,center_one_A01_unit_at_lift W a (i U) cleanW cubic hpW orientW liveW,zero₀,zero₁,first,H0⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
