module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0ChartExclusion
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38OriginalPunctureExclusion
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ChartExclusion

@[expose] public section

/-! Dispatch the three checked vertical centers in the same
oriented integral chart. Selection of a live diagonal, an
integral opposite opening, and verticality are premises. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
open RegularClock ShiftedWords DelayedRatio CubicReads ArchiveQ0

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem actual_oriented_vertical_centers_impossible (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i,i≠F.spine.node 0→D2 A i=0)
    (opposite : beta (F.u/g)≠0)
    (T : ValuationSubring K) (G U V : T)
    (gv : (G:K)=g) (uv : (U:K)=F.t/g) (vv : (V:K)=F.u/g)
    (gbarLive : IsLocalRing.residue T G≠0)
    (hp : (1031:IsLocalRing.ResidueField T)=0)
    (orientation : IsLocalRing.residue T U=559)
    (center : IsLocalRing.residue T V=0 ∨ IsLocalRing.residue T V=1 ∨
      IsLocalRing.residue T V=2) : False := by
  rcases center with h₀|h₁|h₂
  · exact VerticalCenter0TerminalCert.actual_oriented_center_zero_impossible F o lo ng hd
      clean sourceOnly opposite T G U V gv uv vv gbarLive hp orientation h₀
  · exact VerticalCenter1Model.actual_oriented_center_one_puncture_excluded F o lo ng hd
      clean sourceOnly opposite T G U V gv uv vv gbarLive hp orientation h₁
  · exact VerticalCenter2Pivot.actual_oriented_center_two_impossible F o lo ng hd
      clean sourceOnly opposite T G U V gv uv vv gbarLive hp orientation h₂

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening
