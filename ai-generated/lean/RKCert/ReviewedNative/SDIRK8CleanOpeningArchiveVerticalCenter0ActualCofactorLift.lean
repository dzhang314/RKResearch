module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0ActualCofactorTwoJet
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0ActualH0Cubic

@[expose] public section

/-! Single lift of the actual original oriented center-zero
tableau data. The same valued extension, residue map and exact
cubic root serve the physical diagonal and both cubic cofactor
divisibilities. No conclusion about a normalized cofactor unit
or exclusion of this physical chart is made here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
open Polynomial RegularClock ShiftedWords DelayedRatio CubicReads ArchiveQ0
open NormalizedTable VerticalCenter0Model VerticalCenter0TwoJet
open VerticalCenter2Model (rawGate rawGatePoly raw_gate_map actual_raw_gate_zero residue1031Hom)
open IntegerPolyRootReplay.QuadraticAffine

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem actual_oriented_center_zero_raw_cubes_in_lift (F : Frame A b g)
    (o : HasOrder 8 A b) (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i,i≠F.spine.node 0→D2 A i=0)
    (opposite : beta (F.u/g)≠0)
    (T : ValuationSubring K) (G U V : T)
    (gv : (G:K)=g) (uv : (U:K)=F.t/g) (vv : (V:K)=F.u/g)
    (gbarLive : IsLocalRing.residue T G≠0)
    (hp : (1031:IsLocalRing.ResidueField T)=0)
    (orientation : IsLocalRing.residue T U=559)
    (center : IsLocalRing.residue T V=0) :
    ∃ (W : ValuationSubring (AlgebraicClosure K)) (i : T→+*W)
      (j : IsLocalRing.ResidueField T→+*IsLocalRing.ResidueField W) (a : W),
      W.subtype.comp i=(algebraMap K (AlgebraicClosure K)).comp T.subtype ∧
      (IsLocalRing.residue W).comp i=j.comp (IsLocalRing.residue T) ∧
      centerZeroCubic (i U) a=0 ∧ IsLocalRing.residue W a=IsLocalRing.residue W (i G) ∧
      i V≠0 ∧ IsUnit ((rawGatePoly (i U) (0:W)).derivative.eval a) ∧
      (i V)^3∣i G-twoJetPoint a (i V) ∧
      (i V)^3∣archiveRawNormalizedR (i G) (i U) (i V) 0 ∧
      (i V)^3∣archiveRawNormalizedR (i G) (i U) (i V) 1 := by
  have guard : ratioGuard g (F.t/g) (F.u/g)≠0 :=
    (actual_clock_archived_four_minors F o lo ng hd clean sourceOnly opposite).1
  obtain ⟨h0,rt⟩:=actual_oriented_center_zero_h0_nonzero_and_cubic F o lo ng hd clean
    sourceOnly opposite T G U V gv uv vv gbarLive hp orientation center
  have gate : rawGate G U V=0 := by
    apply Subtype.ext
    change T.subtype (rawGate G U V)=0
    rw [raw_gate_map]
    change rawGate (G:K) (U:K) (V:K)=0
    rw [gv,uv,vv]
    exact actual_raw_gate_zero F o lo ng hd guard
  have cleanT : U^2=1+2*U := by
    have h : beta (U:K)=0 := by rwa [uv]
    apply Subtype.ext
    change (U:K)^2=1+2*(U:K)
    exact (sub_eq_zero.mp h).symm
  have puncture : V≠0 := by
    intro bad
    have hz : (V:K)=0 := by
      change T.subtype V=0
      simpa only [map_zero] using congrArg T.subtype bad
    have e : F.u/g=0 := vv.symm.trans hz
    apply guard
    rw [e]
    simp [ratioGuard]
  obtain ⟨W,i,j,a,inside,reduce,cubic,same,du,_⟩:=
    extend_center_zero_gate_near T G U V hp orientation center gbarLive cleanT rt h0 gate
  let σ:=IsLocalRing.residue W
  let f:=j.comp (residue1031Hom T hp)
  have vsmall : σ (i V)=0 := by
    change (σ.comp i) V=0
    rw [reduce,RingHom.comp_apply,center,map_zero]
  have inj : Function.Injective (W.subtype.comp i) := by
    rw [inside]
    exact (algebraMap K (AlgebraicClosure K)).injective.comp (fun x y h=>Subtype.ext h)
  have punctureW : i V≠0 := by
    intro dead
    apply puncture
    apply inj
    simp only [RingHom.comp_apply,dead,map_zero]
  have cleanW : (i U)^2=1+2*i U := by
    simpa only [map_pow,map_add,map_one,map_mul,map_ofNat] using congrArg i cleanT
  have gateW : rawGate (i G) (i U) (i V)=0 := by
    simpa only [raw_gate_map,map_zero] using congrArg i gate
  have twoPoint : IsUnit (2:PointField) := isUnit_iff_exists_inv.mpr ⟨516,by decide⟩
  have twoW : IsUnit (2:W) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    change σ (2:W)≠0
    simpa only [map_ofNat] using (twoPoint.map f).ne_zero
  obtain ⟨half,ih⟩:=isUnit_iff_exists_inv.mp twoW
  obtain ⟨near,e0,e1⟩:=center_zero_actual_raw_R01_divisible (i G) (i U) (i V) a half ih
    vsmall same.symm cleanW cubic du gateW
  exact ⟨W,i,j,a,inside,reduce,cubic,same,punctureW,du,near,e0,e1⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Euler
