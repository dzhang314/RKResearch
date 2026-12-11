module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2RawGate
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/-! For the actual strict clean/source-only/opposite tableau,
the residue V=2 chart at the oriented 1031 place lies on the
literal cubic. The original clocks need not equal the residue
centers, and no punctured jet has been excluded here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Model
open RegularClock ShiftedWords DelayedRatio CubicReads
open NormalizedTable VerticalCenter2Coefficients
open IntegerPolyRootReplay.QuadraticAffine

section Coefficients
variable {R : Type*} [CommRing R]

theorem center_two_cubic_mod_coeff (f : PointField→+*R) (g : R) :
    centerTwoCubic (559:R) g=952+594*g+532*g^2+840*g^3 := by
  have h : (1031:R)=0 := by simpa only [Int.cast_ofNat] using prime_int_zero f
  unfold centerTwoCubic
  linear_combination ((59:R)-318*g+388*g^2)*h

end Coefficients

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

noncomputable def residue1031Hom (T : ValuationSubring K) (hp : (1031:IsLocalRing.ResidueField T)=0) :
    PointField→+*IsLocalRing.ResidueField T := by
  letI : CharP (IsLocalRing.ResidueField T) 1031 :=
    (CharP.charP_iff_prime_eq_zero (R:=IsLocalRing.ResidueField T) (by norm_num : Nat.Prime 1031)).2 hp
  exact ZMod.castHom (dvd_refl 1031) (IsLocalRing.ResidueField T)

theorem actual_raw_gate_residue_zero (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (guard : ratioGuard g (F.t/g) (F.u/g)≠0)
    (T : ValuationSubring K) (G U V : T)
    (gv : (G:K)=g) (uv : (U:K)=F.t/g) (vv : (V:K)=F.u/g) :
    rawGate (IsLocalRing.residue T G) (IsLocalRing.residue T U) (IsLocalRing.residue T V)=0 := by
  have z : rawGate G U V=0 := by
    apply Subtype.ext
    change T.subtype (rawGate G U V)=0
    rw [raw_gate_map]
    change rawGate (G:K) (U:K) (V:K)=0
    rw [gv,uv,vv]
    exact actual_raw_gate_zero F o lo ng hd guard
  have e:=congrArg (IsLocalRing.residue T) z
  rw [raw_gate_map,map_zero] at e
  exact e

/-- Actual H₂ is nonzero in the live oriented center-2 residue.
The needed center minor vanishes by the original guarded-tableau
argument before coefficient reduction. -/
theorem actual_oriented_center2_h2_ne_zero (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i,i≠F.spine.node 0→D2 A i=0)
    (opposite : beta (F.u/g)≠0)
    (T : ValuationSubring K) (G U V : T)
    (gv : (G:K)=g) (uv : (U:K)=F.t/g) (vv : (V:K)=F.u/g)
    (gbarLive : IsLocalRing.residue T G≠0)
    (hp : (1031:IsLocalRing.ResidueField T)=0)
    (orientation : IsLocalRing.residue T U=559)
    (center : IsLocalRing.residue T V=2) :
    semRead ((residue1031Hom T hp).comp orientedBase) (IsLocalRing.residue T G) actualH2≠0 := by
  apply h2_nonzero_of_vertical_minor (residue1031Hom T hp) _ gbarLive
  simpa only [orientation,center] using
    actual_vertical_residue_minors F o lo ng hd clean sourceOnly opposite T G U V
      gv uv vv ((3:Fin 4).succAbove)

theorem actual_oriented_center2_cubic_root (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i,i≠F.spine.node 0→D2 A i=0)
    (opposite : beta (F.u/g)≠0)
    (T : ValuationSubring K) (G U V : T)
    (gv : (G:K)=g) (uv : (U:K)=F.t/g) (vv : (V:K)=F.u/g)
    (gbarLive : IsLocalRing.residue T G≠0)
    (hp : (1031:IsLocalRing.ResidueField T)=0)
    (orientation : IsLocalRing.residue T U=559)
    (center : IsLocalRing.residue T V=2) :
    centerTwoCubic (559:IsLocalRing.ResidueField T) (IsLocalRing.residue T G)=0 := by
  let R:=IsLocalRing.ResidueField T
  let f:=residue1031Hom T hp
  let x:=IsLocalRing.residue T G
  have guard : ratioGuard g (F.t/g) (F.u/g)≠0 :=
    (actual_clock_archived_four_minors F o lo ng hd clean sourceOnly opposite).1
  have h0 : rawGate x (559:R) (2:R)=0 := by
    simpa only [x,orientation,center] using
      actual_raw_gate_residue_zero F o lo ng hd guard T G U V gv uv vv
  have h2 : semRead (f.comp orientedBase) x actualH2≠0 :=
    actual_oriented_center2_h2_ne_zero F o lo ng hd clean sourceOnly opposite T G U V gv uv vv
      gbarLive hp orientation center
  have c : IsUnit (821:PointField) := isUnit_iff_exists_inv.mpr ⟨54,by decide⟩
  have c' : IsUnit (821:R) := by simpa only [map_ofNat] using c.map f
  have z:=(raw_gate_center_two_factor f x).symm.trans h0
  exact (mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_left
    (mul_ne_zero c'.ne_zero (pow_ne_zero 6 gbarLive)))).resolve_right h2

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Model
