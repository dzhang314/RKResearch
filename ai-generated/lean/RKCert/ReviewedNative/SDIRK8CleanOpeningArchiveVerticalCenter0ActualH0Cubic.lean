module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0OmittedThreeMatch
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0PhysicalConditional

@[expose] public section

/-! The actual center-zero omitted-minor unit and its physical
consequence in the original strict clean/source-only/opposite
tableau. The physical conclusion is exactly nonvanishing of H₀
and a residue cubic constraint, not exclusion of the cubic lift. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Model
open RegularClock ShiftedWords DelayedRatio CubicReads
open NormalizedTable VerticalCenter0Record
open VerticalCenter2Model (orientedBase residue1031Hom)
open VerticalCenter0Sparse (actual_center_zero_omitted_three_recorded)
open IntegerPolyRootReplay IntegerPolyRootReplay.QuadraticAffine

theorem actual_center_zero_omitted_three_unit {R : Type*} [CommRing R]
    (f : PointField→+*R) (g : R) (root : eval monicComplement g=0) :
    IsUnit (archiveCenterMinor (0:Fin 3) g (559:R) 0 ((3:Fin 4).succAbove)) :=
  actual_center_zero_omitted_three_unit_of_read f g root
    (fun h=>actual_center_zero_omitted_three_recorded f g h)

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem actual_oriented_center_zero_h0_nonzero_and_cubic (F : Frame A b g)
    (o : HasOrder 8 A b) (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i,i≠F.spine.node 0→D2 A i=0)
    (opposite : beta (F.u/g)≠0)
    (T : ValuationSubring K) (G U V : T)
    (gv : (G:K)=g) (uv : (U:K)=F.t/g) (vv : (V:K)=F.u/g)
    (gbarLive : IsLocalRing.residue T G≠0)
    (hp : (1031:IsLocalRing.ResidueField T)=0)
    (orientation : IsLocalRing.residue T U=559) (center : IsLocalRing.residue T V=0) :
    semRead ((residue1031Hom T hp).comp orientedBase) (IsLocalRing.residue T G) actualH0≠0 ∧
      centerZeroCubic (559:IsLocalRing.ResidueField T) (IsLocalRing.residue T G)=0 := by
  have h : ExactMinorRead (IsLocalRing.residue T G) :=
    fun hroot=>actual_center_zero_omitted_three_recorded (residue1031Hom T hp) _ hroot
  exact actual_oriented_center_zero_h0_nonzero_and_cubic_of_read F o lo ng hd clean sourceOnly opposite
    T G U V gv uv vv gbarLive hp orientation center h

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Model
