module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1MiddlePaidRead
import RKCert.ReviewedNative.SmallIntegerRootResidue

@[expose] public section

/-! Substitute a paid denominator in each exact middle numerator.
The front guard uses its prime-reduced coefficient only under
the same actual PointField map. No modular remainder is computed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open NormalizedTable IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open VerticalCenter2Coefficients (prime_int_zero)

local infixl:65 " ⊞ " => Packing.Expr.plus
local infixl:65 " ⊟ " => Packing.Expr.minus
local infixl:70 " ⊠ " => Packing.Expr.times

def centerOnePaidMiddleZ4Expr : Expr :=
  centerOneMiddleZ4 centerOneAllColumnResidues centerOnePaidRawExpr

def centerOnePaidMiddleX3WithZ (z : Expr) : Expr :=
  let c:=centerOneMiddleEntry centerOneAllColumnResidues
  let r:=centerOnePaidRawExpr
  .coeff (-554) (centerOneMiddleX ⊠ z) ⊟
    centerOneMiddleX ⊠ centerOneMiddleX ⊠ (r 0 ⊠ c 1 1 ⊞ r 2 ⊠ c 3 1) ⊞
    .coeff (centerOneMiddleGuard % 1031) (centerOneMiddleX ⊠ (r 0 ⊠ c 0 0 ⊞ r 2 ⊠ c 2 0))

def centerOnePaidMiddleX4WithZ (z : Expr) : Expr :=
  let c:=centerOneMiddleEntry centerOneAllColumnResidues
  let r:=centerOnePaidRawExpr
  (centerOneMiddleOne ⊟ .coeff 4 centerOneMiddleX) ⊠ z ⊞
    centerOneMiddleX ⊠ centerOneMiddleX ⊠ (r 0 ⊠ c 2 1 ⊞ r 1 ⊠ c 3 1)

variable {R : Type*} [CommRing R]

private theorem middle_guard_mod_cast (f : PointField→+*R) :
    ((centerOneMiddleGuard % 1031 : ℤ):R)=(centerOneMiddleGuard:R) :=
  SmallResidue.cast_emod 1031 centerOneMiddleGuard (prime_int_zero f)

theorem actual_center_one_paid_middle_z4_read (f : PointField→+*R) (g : R) :
    (archiveRawReducedDeck g (559:R) (1:R) 4).z=Packing.read g centerOnePaidMiddleZ4Expr :=
  (actual_center_one_middle_pairs_of_paid_reads f g).2.2.2

theorem actual_center_one_paid_middle_x3_with_z_read (f : PointField→+*R) (g : R) (z : Expr)
    (hz : (archiveRawReducedDeck g (559:R) (1:R) 3).z=Packing.read g z) :
    (archiveRawReducedDeck g (559:R) (1:R) 3).x=Packing.read g (centerOnePaidMiddleX3WithZ z) := by
  have h : Packing.read g (centerOneMiddleZ3 centerOneAllColumnResidues centerOnePaidRawExpr)=
      Packing.read g z :=
    (actual_center_one_paid_middle_z3_read f g).symm.trans hz
  calc
    _=Packing.read g (centerOneMiddleX3 centerOneAllColumnResidues centerOnePaidRawExpr) :=
      (actual_center_one_middle_pairs_of_paid_reads f g).1
    _=_:=by
      simp only [centerOneMiddleX3,centerOnePaidMiddleX3WithZ,Packing.read,middle_guard_mod_cast f,h]

theorem actual_center_one_paid_middle_x4_with_z_read (f : PointField→+*R) (g : R) (z : Expr)
    (hz : (archiveRawReducedDeck g (559:R) (1:R) 4).z=Packing.read g z) :
    (archiveRawReducedDeck g (559:R) (1:R) 4).x=Packing.read g (centerOnePaidMiddleX4WithZ z) := by
  have h : Packing.read g (centerOneMiddleZ4 centerOneAllColumnResidues centerOnePaidRawExpr)=
      Packing.read g z :=
    (actual_center_one_paid_middle_z4_read f g).symm.trans hz
  calc
    _=Packing.read g (centerOneMiddleX4 centerOneAllColumnResidues centerOnePaidRawExpr) :=
      (actual_center_one_middle_pairs_of_paid_reads f g).2.2.1
    _=_:=by
      simp only [centerOneMiddleX4,centerOnePaidMiddleX4WithZ,Packing.read,h]

theorem center_one_middle_read_of_prime_carry (f : PointField→+*R) (g : R) (e : Expr) (r k : ZP)
    {B : ℕ} (check : equalCheck B e (.plus (.atom r) (.coeff 1031 (.atom k)))=true) :
    Packing.read g e=eval r g := by
  simpa only [Packing.read,prime_int_zero f,zero_mul,add_zero] using eq_of_packed g check

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
