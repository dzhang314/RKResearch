module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1MiddleZ3Residue
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1MiddleZ4X4Residue
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1MiddleX3Residue
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1SuffixTerminalRead

@[expose] public section

/-! Substitute the four checked middle coordinates into the three
actual suffix products. The first product is unconditional under
the oriented map, while the other two inherit only the X3 root
premise. No suffix remainder or later word is computed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open NormalizedTable IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open VerticalCenter1Record (monicComplement)

local infixl:65 " ⊞ " => Packing.Expr.plus
local infixl:70 " ⊠ " => Packing.Expr.times

def centerOnePaidSuffixProducts : Fin 3→Expr :=
  let z3 : Expr := .atom centerOneMiddleZ3Residue
  let z4 : Expr := .atom centerOneMiddleZ4Residue
  let x3 : Expr := .atom centerOneMiddleX3Residue
  let x4 : Expr := .atom centerOneMiddleX4Residue
  ![z3 ⊠ z4,z3 ⊠ x4 ⊞ x3 ⊠ z4,x3 ⊠ x4]

variable {R : Type*} [CommRing R]

theorem actual_center_one_paid_suffix_z_product (f : PointField→+*R) (g : R) :
    let p:=archiveRawReducedDeck g (559:R) (1:R)
    (p 3).z*(p 4).z=Packing.read g (centerOnePaidSuffixProducts 0) := by
  let p:=archiveRawReducedDeck g (559:R) (1:R)
  change (p 3).z*(p 4).z=eval centerOneMiddleZ3Residue g*eval centerOneMiddleZ4Residue g
  rw [actual_center_one_middle_z3_residue f g,actual_center_one_middle_z4_residue f g]

theorem actual_center_one_paid_suffix_cross_product (f : PointField→+*R) (g : R)
    (root : eval monicComplement g=0) :
    let p:=archiveRawReducedDeck g (559:R) (1:R)
    (p 3).z*(p 4).x+(p 3).x*(p 4).z=Packing.read g (centerOnePaidSuffixProducts 1) := by
  let p:=archiveRawReducedDeck g (559:R) (1:R)
  change (p 3).z*(p 4).x+(p 3).x*(p 4).z=
    eval centerOneMiddleZ3Residue g*eval centerOneMiddleX4Residue g+
      eval centerOneMiddleX3Residue g*eval centerOneMiddleZ4Residue g
  rw [actual_center_one_middle_z3_residue f g,actual_center_one_middle_x4_residue f g,
    actual_center_one_middle_x3_residue f g root,actual_center_one_middle_z4_residue f g]

theorem actual_center_one_paid_suffix_x_product (f : PointField→+*R) (g : R)
    (root : eval monicComplement g=0) :
    let p:=archiveRawReducedDeck g (559:R) (1:R)
    (p 3).x*(p 4).x=Packing.read g (centerOnePaidSuffixProducts 2) := by
  let p:=archiveRawReducedDeck g (559:R) (1:R)
  change (p 3).x*(p 4).x=eval centerOneMiddleX3Residue g*eval centerOneMiddleX4Residue g
  rw [actual_center_one_middle_x3_residue f g root,actual_center_one_middle_x4_residue f g]

theorem actual_center_one_paid_suffix_reads (f : PointField→+*R) (g : R)
    (root : eval monicComplement g=0) :
    CenterOneSuffixReads g (archiveRawReducedDeck g (559:R) (1:R)) centerOnePaidSuffixProducts :=
  ⟨actual_center_one_paid_suffix_z_product f g,actual_center_one_paid_suffix_cross_product f g root,
    actual_center_one_paid_suffix_x_product f g root⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
