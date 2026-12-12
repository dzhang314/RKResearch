module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2TerminalNonzero
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ClearedTerminalPhysical
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Close just the oriented live center-two chart of the original
tableau. The exact punctured contradiction lives in the already
paid common valued extension; its obstruction descends by the
same minor map. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
open Polynomial RegularClock ShiftedWords DelayedRatio CubicReads ArchiveQ0
open VerticalCenter2Model NormalizedTable
open IntegerPolyRootReplay.QuadraticAffine

theorem original_center_two_puncture_minor_ne_zero {K : Type*} [Field K] [CharZero K]
    (T : ValuationSubring K) (g u v : T) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (orient : IsLocalRing.residue T u=559) (center : IsLocalRing.residue T v=2)
    (ng : IsLocalRing.residue T g≠0) (clean : u^2=1+2*u)
    (root : centerTwoCubic (559:IsLocalRing.ResidueField T) (IsLocalRing.residue T g)=0)
    (live : semRead ((residue1031Hom T hp).comp orientedBase) (IsLocalRing.residue T g) actualH2≠0)
    (actual : rawGate g u v=0) (puncture : v-2≠0) :
    archiveCenterMinor 2 g u v ((3:Fin 4).succAbove)≠0 := by
  obtain ⟨W,i,j,a,w,inside,reduce,cubic,same,_,_,_,inverse,near⟩:=
    extend_center_two_gate_second_order T g u v hp orient center ng clean root live actual puncture
  let f:=j.comp (residue1031Hom T hp)
  let σ:=IsLocalRing.residue W
  have read (b : T) : σ (i b)=j (IsLocalRing.residue T b) := DFunLike.congr_fun reduce b
  have wu : σ (i u)=559 := by rw [read,orient,map_ofNat]
  have wv : σ (i v)=2 := by rw [read,center,map_ofNat]
  have wg : σ (i g)≠0 := by
    rw [read]
    intro dead
    exact ng (j.injective (dead.trans (map_zero j).symm))
  have wa : σ a≠0 := by
    rwa [same]
  have rwRoot : centerTwoCubic (559:IsLocalRing.ResidueField W) (σ (i g))=0 := by
    have e : centerTwoCubic (559:IsLocalRing.ResidueField W) (σ a)=0 := by
      simpa only [center_two_cubic_map,map_zero,wu] using congrArg σ cubic
    have h : σ a=σ (i g) := same
    rwa [←h]
  have cleanW : i u^2=1+2*i u := by
    simpa only [map_pow,map_add,map_one,map_mul,map_ofNat] using congrArg i clean
  have injective : Function.Injective (W.subtype.comp i) := by
    rw [inside]
    exact (algebraMap K (AlgebraicClosure K)).injective.comp (fun x y h=>Subtype.ext h)
  have liveW : i v-2≠0 := by
    intro bad
    apply puncture
    apply injective
    change W.subtype (i (v-2))=W.subtype (i 0)
    apply congrArg W.subtype
    simpa only [map_sub,map_ofNat,map_zero] using bad
  have gateW : rawGate (i g) (i u) (i v)=0 := by
    simpa only [raw_gate_map,map_zero] using congrArg i actual
  have head := literal_cleared_terminal_nonzero f (σ (i g)) wg rwRoot
  have nozero := actual_center_two_minor_ne_zero_of_cleared_read f (i g) (i u) (i v) a w
    wu wv same wa liveW cleanW cubic inverse near gateW head
  intro dead
  exact nozero (by simpa only [archive_center_minor_map,map_zero] using congrArg i dead)

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem actual_oriented_center_two_impossible (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i,i≠F.spine.node 0→D2 A i=0)
    (opposite : beta (F.u/g)≠0)
    (T : ValuationSubring K) (G U V : T)
    (gv : (G:K)=g) (uv : (U:K)=F.t/g) (vv : (V:K)=F.u/g)
    (gbarLive : IsLocalRing.residue T G≠0)
    (hp : (1031:IsLocalRing.ResidueField T)=0)
    (orientation : IsLocalRing.residue T U=559)
    (center : IsLocalRing.residue T V=2) : False := by
  let pick:=(3:Fin 4).succAbove
  have guard : ratioGuard g (F.t/g) (F.u/g)≠0 :=
    (actual_clock_archived_four_minors F o lo ng hd clean sourceOnly opposite).1
  have live := actual_oriented_center2_h2_ne_zero F o lo ng hd clean sourceOnly opposite
    T G U V gv uv vv gbarLive hp orientation center
  have root := actual_oriented_center2_cubic_root F o lo ng hd clean sourceOnly opposite
    T G U V gv uv vv gbarLive hp orientation center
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
  have puncture : V-2≠0 := by
    intro dead
    have p : (V:K)=2 := by
      change T.subtype V=(2:K)
      simpa only [map_ofNat] using congrArg T.subtype (sub_eq_zero.mp dead)
    have k : F.u/g=2 := vv.symm.trans p
    apply guard
    have factor : ratioGuard g (F.t/g) (F.u/g)=g^4*rearGuard (F.t/g)*rearGuard (F.u/g) := by
      simp [ratioGuard,rearGuard,mul_assoc]
    rw [factor,k]
    simp [rearGuard]
  have two : IsUnit (2:K) := isUnit_iff_exists_inv'.mpr
    ⟨(2:K)⁻¹,inv_mul_cancel₀ (by norm_num : (2:K)≠0)⟩
  have z : archiveCenterMinor 2 G U V pick=0 := by
    apply Subtype.ext
    change T.subtype (archiveCenterMinor 2 G U V pick)=0
    rw [archive_center_minor_map]
    change archiveCenterMinor 2 (G:K) (U:K) (V:K) pick=0
    rw [gv,uv,vv,archive_center_minor_read two,
      actual_vertical_quotient_minors F o lo ng hd clean sourceOnly opposite pick,mul_zero]
  exact original_center_two_puncture_minor_ne_zero T G U V hp orientation center
    gbarLive cleanT root live gate puncture z

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
