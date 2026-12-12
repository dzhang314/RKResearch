module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0TerminalWordCarry
import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRawReducedMap

@[expose] public section

/-! The seven-slot joint inverse checks both residue factors.
The actual r₀ premise for the short word comes from the mapped
cube equation. No chart contradiction is stated here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0TerminalCert
open NormalizedTable (PointField)
open VerticalCenter0Model (centerZeroCubic)
open VerticalCenter0TerminalData
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

variable {R : Type*} [CommRing R]

private def jointTerminalExpr : Expr :=
  .times (.atom terminalInverse) (.times (.atom clockRemainder) (.atom wordRemainder))

private theorem joint_check :
    equalCheck unitBase jointTerminalExpr (terminalCarryRhs [1] unitQuotient unitCarry)=true := by
  decide

theorem center_zero_terminal_residue_units (f : PointField→+*R) (x : R)
    (root : centerZeroCubic (559:R) x=0) :
    IsUnit (IntegerPolyRootReplay.eval clockRemainder x) ∧
      IsUnit (IntegerPolyRootReplay.eval wordRemainder x) := by
  have one : IntegerPolyRootReplay.eval [1] x=1 := by simp [IntegerPolyRootReplay.eval]
  have paid : IntegerPolyRootReplay.eval terminalInverse x*
      (IntegerPolyRootReplay.eval clockRemainder x*IntegerPolyRootReplay.eval wordRemainder x)=1 := by
    simpa only [jointTerminalExpr,Packing.read,one] using read_terminal_carry f x root joint_check
  have both : IsUnit (IntegerPolyRootReplay.eval clockRemainder x*IntegerPolyRootReplay.eval wordRemainder x) :=
    isUnit_iff_exists_inv'.mpr ⟨_,paid⟩
  exact IsUnit.mul_iff.mp both

/-- This is the same actual r₀ in the cube split, not a
statement that every residue model root has a lift. -/
theorem literal_center_zero_r0_zero_of_cube [IsLocalRing R] (g u v h₀ : R)
    (orient : IsLocalRing.residue R u=559) (small : IsLocalRing.residue R v=0)
    (cube : archiveRawNormalizedR g u v 0=v^3*h₀) :
    archiveRawNormalizedR (IsLocalRing.residue R g) (559:IsLocalRing.ResidueField R) 0 0=0 := by
  let F:=IsLocalRing.ResidueField R
  let ρ : R→+*F:=IsLocalRing.residue R
  have uMap : ρ u=(559:F) := orient
  have vMap : ρ v=(0:F) := small
  have mapped : ρ (archiveRawNormalizedR g u v 0)=
      archiveRawNormalizedR (ρ g) (559:F) 0 0 := by
    calc
      _ = archiveRawNormalizedR (ρ g) (ρ u) (ρ v) 0 :=
        archive_raw_normalized_R_map ρ g u v 0
      _ = _ := by rw [uMap,vMap]
  have z : ρ (v^3)=(0:F) := by rw [map_pow,vMap]; simp
  calc
    _ = ρ (archiveRawNormalizedR g u v 0) := mapped.symm
    _ = ρ (v^3*h₀) := congrArg ρ cube
    _ = 0 := by rw [map_mul,z,zero_mul]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0TerminalCert
