module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0TerminalNonzero
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0ActualCofactorLift
import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalPhysical
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2H2Link

@[expose] public section

/-! Exclude the original oriented center-zero tableau chart.
The same valued extension serves the cofactor cubes and the
transported omitted-three minor. No other chart is asserted. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0TerminalCert
open RegularClock ShiftedWords DelayedRatio CubicReads ArchiveQ0
open NormalizedTable (PointField)
open VerticalCenter0Deck
open VerticalCenter0Model (centerZeroCubic center_zero_cubic_map)
open VerticalCenter0Euler (actual_oriented_center_zero_raw_cubes_in_lift)
open VerticalCenter0R2 (actual_oriented_center_zero_r2_unit)
open VerticalCenter2Model (rawGate raw_gate_map actual_raw_gate_zero residue1031Hom two_unit)

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem actual_oriented_center_zero_impossible (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i,i≠F.spine.node 0→D2 A i=0)
    (opposite : beta (F.u/g)≠0)
    (T : ValuationSubring K) (G U V : T)
    (gv : (G:K)=g) (uv : (U:K)=F.t/g) (vv : (V:K)=F.u/g)
    (gbarLive : IsLocalRing.residue T G≠0)
    (hp : (1031:IsLocalRing.ResidueField T)=0)
    (orientation : IsLocalRing.residue T U=559)
    (center : IsLocalRing.residue T V=0) : False := by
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
  have zeroT : archiveCenterMinor 0 G U V pick=0 := by
    have twoK : IsUnit (2:K) := isUnit_iff_ne_zero.mpr two_ne_zero
    apply Subtype.ext
    change T.subtype (archiveCenterMinor 0 G U V pick)=0
    rw [archive_center_minor_map]
    change archiveCenterMinor 0 (G:K) (U:K) (V:K) pick=0
    rw [gv,uv,vv,archive_center_minor_read twoK,
      actual_vertical_quotient_minors F o lo ng hd clean sourceOnly opposite pick,mul_zero]
  obtain ⟨W,i,j,a,_,reduce,cubic,same,puncture,_,nearD,r₀D,r₁D⟩ :=
    actual_oriented_center_zero_raw_cubes_in_lift F o lo ng hd clean sourceOnly opposite
      T G U V gv uv vv gbarLive hp orientation center
  obtain ⟨t,near⟩:=nearD
  obtain ⟨h₀,r₀⟩:=r₀D
  obtain ⟨h₁,r₁⟩:=r₁D
  let k:=IsLocalRing.ResidueField W
  let ρ : W→+*k:=IsLocalRing.residue W
  let f : PointField→+*k:=j.comp (residue1031Hom T hp)
  let x:=ρ (i G)
  have res (z : T) : ρ (i z)=j (IsLocalRing.residue T z) :=
    DFunLike.congr_fun reduce z
  have orientW : ρ (i U)=(559:k) := by rw [res,orientation,map_ofNat]
  have smallW : ρ (i V)=(0:k) := by rw [res,center,map_zero]
  have nx : x≠0 := by
    intro dead
    exact gbarLive (j.injective ((res G).symm.trans (dead.trans (map_zero j).symm)))
  have sameRead : ρ a=x := same
  have zeroρ : ρ (0:W)=(0:k) := map_zero ρ
  have cleanW : (i U)^2=1+2*i U := by
    simpa only [map_pow,map_add,map_one,map_mul,map_ofNat] using congrArg i cleanT
  have cleanX : (559:k)^2=1+2*559 := by
    simpa only [map_pow,map_add,map_one,map_mul,map_ofNat,orientW] using congrArg ρ cleanW
  have rootA : centerZeroCubic (559:k) (ρ a)=0 := calc
    centerZeroCubic (559:k) (ρ a)=centerZeroCubic (ρ (i U)) (ρ a) :=
      congrArg (fun z : k=>centerZeroCubic z (ρ a)) orientW.symm
    _=ρ (centerZeroCubic (i U) a) := (center_zero_cubic_map ρ (i U) a).symm
    _=0 := (congrArg ρ cubic).trans zeroρ
  have rootX : centerZeroCubic (559:k) x=0 :=
    (congrArg (centerZeroCubic (559:k)) sameRead).symm.trans rootA
  have twoW : IsUnit (2:W) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit (2:W)).mp
    change ρ (2:W)≠0
    simpa only [map_ofNat] using (two_unit f).ne_zero
  obtain ⟨half,inv⟩:=isUnit_iff_exists_inv.mp twoW
  have live₂ : ρ (archiveRawNormalizedR a (i U) (0:W) 2)≠0 :=
    ((actual_oriented_center_zero_r2_unit f a (i U) (0:W) orientW zeroρ rootA).map ρ).ne_zero
  have read₂ : ρ (archiveRawNormalizedR a (i U) (0:W) 2)=
      archiveRawNormalizedR x (559:k) 0 2 := calc
    _=archiveRawNormalizedR (ρ a) (ρ (i U)) (ρ (0:W)) 2 :=
      archive_raw_normalized_R_map ρ a (i U) (0:W) 2
    _=_ := by rw [sameRead,orientW,zeroρ]
  have liveLiteral₂ : archiveRawNormalizedR x (559:k) 0 2≠0 :=
    fun dead=>live₂ (read₂.trans dead)
  have zeroLiteral₀ : archiveRawNormalizedR x (559:k) 0 0=0 :=
    literal_center_zero_r0_zero_of_cube (i G) (i U) (i V) h₀ orientW smallW r₀
  have gateW : rawGate (i G) (i U) (i V)=0 :=
    (raw_gate_map i G U V).symm.trans ((congrArg i gateT).trans (map_zero i))
  have zeroW : archiveCenterMinor 0 (i G) (i U) (i V) pick=0 :=
    (archive_center_minor_map i 0 G U V pick).symm.trans ((congrArg i zeroT).trans (map_zero i))
  have dead : literalCenterZeroTerminalDet x (559:k)
      (centerZeroTerminalB x) (centerZeroTerminalN x)=0 :=
    actual_center_zero_literal_terminal_zero_of_minor (i G) (i U) (i V) a half t h₀ h₁ f
      inv orientW cleanW cubic puncture smallW sameRead.symm near r₀ r₁ gateW live₂ zeroW
  exact literal_center_zero_terminal_nonzero f x nx cleanX rootX zeroLiteral₀ liveLiteral₂ dead

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0TerminalCert
