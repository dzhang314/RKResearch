module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0RecordedBezout
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0H0Factor
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2Physical
import Mathlib.Algebra.GroupWithZero.Units.Basic

@[expose] public section

/-! The last physical transfer, with the actual omitted-minor fit explicit.
No arbitrary row or recorded inverse is substituted for the original
tableau residual. The resulting residue cubic constraint is not a
punctured-lift exclusion. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Model
open RegularClock ShiftedWords DelayedRatio CubicReads
open NormalizedTable VerticalCenter0Record
open VerticalCenter2Model (rawGate orientedBase oriented_base_sqrt oriented_opening_read
  residue1031Hom actual_raw_gate_residue_zero)
open VerticalCenter2Coefficients (prime_int_zero)
open VerticalCenter2Cross (baseOpening)
open IntegerPolyRootReplay IntegerPolyRootReplay.QuadraticAffine

/-- The one remaining match: the actual omitted-row-3 center minor,
not the pre-clearing minor, equals the recorded root read. -/
abbrev ExactMinorRead {R : Type*} [CommRing R] (g : R) : Prop :=
  eval monicComplement g=0 →
    archiveCenterMinor (0:Fin 3) g (559:R) 0 ((3:Fin 4).succAbove)=eval recordedMinor g

theorem actual_center_zero_omitted_three_unit_of_read {R : Type*} [CommRing R]
    (f : PointField→+*R) (g : R) (root : eval monicComplement g=0)
    (read : ExactMinorRead g) :
    IsUnit (archiveCenterMinor (0:Fin 3) g (559:R) 0 ((3:Fin 4).succAbove)) := by
  rw [read root]
  exact recorded_minor_unit g (prime_int_zero f) root

private theorem point_unit {R : Type*} [CommRing R] (f : PointField→+*R) (a b : ℕ)
    (h : (a:PointField)*(b:PointField)=1) : IsUnit (a:R) := by
  have u : IsUnit (a:PointField) := isUnit_iff_exists_inv.mpr ⟨b,h⟩
  simpa only [map_natCast] using u.map f

theorem actual_center_zero_h0_nonzero_of_read {R : Type*} [Field R] (f : PointField→+*R) (g : R)
    (minorZero : archiveVerticalMinor g (559:R) 0 ((3:Fin 4).succAbove)=0)
    (read : ExactMinorRead g) :
    semRead (f.comp orientedBase) g actualH0≠0 := by
  have sq : (f.comp orientedBase) (Zsqrtd.sqrtd:Base)=(558:R) := by
    simp only [RingHom.comp_apply,oriented_base_sqrt,map_ofNat]
  intro zero
  rw [actual_h0_read_of_sqrt (f.comp orientedBase) g sq (prime_int_zero f)] at zero
  have scale : IsUnit (642:R) := by
    simpa only [Nat.cast_ofNat] using point_unit f 642 705 (by decide)
  have root : eval monicComplement g=0 := (mul_eq_zero.mp zero).resolve_left scale.ne_zero
  have two : IsUnit (2:R) := by
    simpa only [Nat.cast_ofNat] using point_unit f 2 516 (by decide)
  have h : archiveCenterMinor (0:Fin 3) g (559:R) 0 ((3:Fin 4).succAbove)=0 := by
    rw [archive_center_minor_read two,minorZero,mul_zero]
  exact (actual_center_zero_omitted_three_unit_of_read f g root read).ne_zero h

theorem center_zero_h0_nonzero_and_cubic_of_read {R : Type*} [Field R]
    (f : PointField→+*R) (g : R) (live : g≠0) (gateZero : rawGate g (559:R) 0=0)
    (minorZero : archiveVerticalMinor g (559:R) 0 ((3:Fin 4).succAbove)=0)
    (read : ExactMinorRead g) :
    semRead (f.comp orientedBase) g actualH0≠0 ∧ centerZeroCubic (559:R) g=0 := by
  have nz:=actual_center_zero_h0_nonzero_of_read f g minorZero read
  have u : (f.comp orientedBase) baseOpening=(559:R) := oriented_opening_read f
  have product:=raw_gate_center_zero_factor (f.comp orientedBase) g
  rw [u,gateZero] at product
  have z : (2:PointField)^46*7^3=1001 := by decide
  have scale : (2:R)^46*7^3=(1001:R) := by
    simpa only [map_mul,map_pow,map_ofNat] using congrArg f z
  rw [scale] at product
  have factor : IsUnit (1001:R) := by
    simpa only [Nat.cast_ofNat] using point_unit f 1001 378 (by decide)
  refine ⟨nz,?_⟩
  exact (mul_eq_zero.mp ((mul_eq_zero.mp product.symm).resolve_left
    (mul_ne_zero factor.ne_zero (pow_ne_zero 6 live)))).resolve_right nz

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- Final physical interface: only the actual compiled center-zero
minor read remains a premise. No residue cubic root is postulated. -/
theorem actual_oriented_center_zero_h0_nonzero_and_cubic_of_read (F : Frame A b g)
    (o : HasOrder 8 A b) (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i,i≠F.spine.node 0→D2 A i=0)
    (opposite : beta (F.u/g)≠0)
    (T : ValuationSubring K) (G U V : T)
    (gv : (G:K)=g) (uv : (U:K)=F.t/g) (vv : (V:K)=F.u/g)
    (gbarLive : IsLocalRing.residue T G≠0)
    (hp : (1031:IsLocalRing.ResidueField T)=0)
    (orientation : IsLocalRing.residue T U=559) (center : IsLocalRing.residue T V=0)
    (read : ExactMinorRead (IsLocalRing.residue T G)) :
    semRead ((residue1031Hom T hp).comp orientedBase) (IsLocalRing.residue T G) actualH0≠0 ∧
      centerZeroCubic (559:IsLocalRing.ResidueField T) (IsLocalRing.residue T G)=0 := by
  let f:=residue1031Hom T hp
  let x:=IsLocalRing.residue T G
  have guard : ratioGuard g (F.t/g) (F.u/g)≠0 :=
    (actual_clock_archived_four_minors F o lo ng hd clean sourceOnly opposite).1
  have gate : rawGate x (559:IsLocalRing.ResidueField T) 0=0 := by
    simpa only [x,orientation,center] using
      actual_raw_gate_residue_zero F o lo ng hd guard T G U V gv uv vv
  have minor : archiveVerticalMinor x (559:IsLocalRing.ResidueField T) 0 ((3:Fin 4).succAbove)=0 := by
    simpa only [x,orientation,center] using
      actual_vertical_residue_minors F o lo ng hd clean sourceOnly opposite T G U V gv uv vv
        ((3:Fin 4).succAbove)
  exact center_zero_h0_nonzero_and_cubic_of_read f x gbarLive gate minor read

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Model
