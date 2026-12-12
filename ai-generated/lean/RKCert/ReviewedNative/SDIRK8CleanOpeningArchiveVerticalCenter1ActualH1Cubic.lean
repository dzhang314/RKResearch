module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1FinalScaledMinorUnit
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1FactorChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1H1Factor
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2Physical
import Mathlib.Algebra.GroupWithZero.Units.Basic

@[expose] public section

/-! Original-tableau H₁ exclusion at the live oriented center-one
residue, followed by the literal residue cubic. The selected minor
unit is already checked at a root of monicComplement. No lift in
the original valuation ring and no punctured jet is asserted. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
open RegularClock ShiftedWords DelayedRatio CubicReads
open NormalizedTable
open VerticalCenter1Record (monicComplement actual_h1_read_of_sqrt)
open VerticalCenter1Sparse (actual_center_one_omitted_three_unit)
open VerticalCenter2Model (rawGate orientedBase oriented_base_sqrt oriented_opening_read
  residue1031Hom actual_raw_gate_residue_zero)
open VerticalCenter2Coefficients (prime_int_zero)
open VerticalCenter2Cross (baseOpening)
open IntegerPolyRootReplay IntegerPolyRootReplay.QuadraticAffine

private theorem point_unit {R : Type*} [CommRing R] (f : PointField→+*R) (a b : ℕ)
    (h : (a:PointField)*(b:PointField)=1) : IsUnit (a:R) := by
  have u : IsUnit (a:PointField) := isUnit_iff_exists_inv.mpr ⟨b,h⟩
  simpa only [map_natCast] using u.map f

theorem center_one_h1_nonzero_of_vertical_minor {R : Type*} [Field R] (f : PointField→+*R) (g : R)
    (live : g≠0)
    (minorZero : archiveVerticalMinor g (559:R) (1:R) ((3:Fin 4).succAbove)=0) :
    semRead (f.comp orientedBase) g actualH1≠0 := by
  have sq : (f.comp orientedBase) (Zsqrtd.sqrtd:Base)=(558:R) := by
    simp only [RingHom.comp_apply,oriented_base_sqrt,map_ofNat]
  intro zero
  rw [actual_h1_read_of_sqrt (f.comp orientedBase) g sq (prime_int_zero f)] at zero
  have c : IsUnit (665:R) := by
    simpa only [Nat.cast_ofNat] using point_unit f 665 200 (by decide)
  have root : eval monicComplement g=0 :=
    (mul_eq_zero.mp zero).resolve_left (mul_ne_zero c.ne_zero (pow_ne_zero 3 live))
  have two : IsUnit (2:R) := by
    simpa only [Nat.cast_ofNat] using point_unit f 2 516 (by decide)
  have z : archiveCenterMinor (1:Fin 3) g (559:R) (1:R) ((3:Fin 4).succAbove)=0 := by
    rw [archive_center_minor_read two,minorZero,mul_zero]
  exact (actual_center_one_omitted_three_unit f g root).ne_zero z

theorem center_one_h1_nonzero_and_cubic_of_vertical_minor {R : Type*} [Field R]
    (f : PointField→+*R) (g : R) (live : g≠0) (gateZero : rawGate g (559:R) (1:R)=0)
    (minorZero : archiveVerticalMinor g (559:R) (1:R) ((3:Fin 4).succAbove)=0) :
    semRead (f.comp orientedBase) g actualH1≠0 ∧ centerOneCubic (559:R) g=0 := by
  have nz:=center_one_h1_nonzero_of_vertical_minor f g live minorZero
  have u : (f.comp orientedBase) baseOpening=(559:R) := oriented_opening_read f
  have product:=raw_gate_center_one_factor (f.comp orientedBase) g
  rw [u,gateZero] at product
  have two : IsUnit (2:R) := by
    simpa only [Nat.cast_ofNat] using point_unit f 2 516 (by decide)
  have seven : IsUnit (7:R) := by
    simpa only [Nat.cast_ofNat] using point_unit f 7 442 (by decide)
  have prefactor : (2:R)^46*7^3*g^6≠0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 46 two.ne_zero) (pow_ne_zero 3 seven.ne_zero))
      (pow_ne_zero 6 live)
  refine ⟨nz,?_⟩
  exact (mul_eq_zero.mp ((mul_eq_zero.mp product.symm).resolve_left prefactor)).resolve_right nz

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- Both conclusions concern the same original tableau and the
specified residue place. The original rear value need not equal 1. -/
theorem actual_oriented_center_one_h1_nonzero_and_cubic (F : Frame A b g)
    (o : HasOrder 8 A b) (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i,i≠F.spine.node 0→D2 A i=0)
    (opposite : beta (F.u/g)≠0)
    (T : ValuationSubring K) (G U V : T)
    (gv : (G:K)=g) (uv : (U:K)=F.t/g) (vv : (V:K)=F.u/g)
    (gbarLive : IsLocalRing.residue T G≠0)
    (hp : (1031:IsLocalRing.ResidueField T)=0)
    (orientation : IsLocalRing.residue T U=559) (center : IsLocalRing.residue T V=1) :
    semRead ((residue1031Hom T hp).comp orientedBase) (IsLocalRing.residue T G) actualH1≠0 ∧
      centerOneCubic (559:IsLocalRing.ResidueField T) (IsLocalRing.residue T G)=0 := by
  let R:=IsLocalRing.ResidueField T
  let f:=residue1031Hom T hp
  let x:=IsLocalRing.residue T G
  have guard : ratioGuard g (F.t/g) (F.u/g)≠0 :=
    (actual_clock_archived_four_minors F o lo ng hd clean sourceOnly opposite).1
  have gate : rawGate x (559:R) (1:R)=0 := by
    simpa only [x,orientation,center] using
      actual_raw_gate_residue_zero F o lo ng hd guard T G U V gv uv vv
  have minor : archiveVerticalMinor x (559:R) (1:R) ((3:Fin 4).succAbove)=0 := by
    simpa only [x,orientation,center] using
      actual_vertical_residue_minors F o lo ng hd clean sourceOnly opposite T G U V gv uv vv
        ((3:Fin 4).succAbove)
  exact center_one_h1_nonzero_and_cubic_of_vertical_minor f x gbarLive gate minor

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
