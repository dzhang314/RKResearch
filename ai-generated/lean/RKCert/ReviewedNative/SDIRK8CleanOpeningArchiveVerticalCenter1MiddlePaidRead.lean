module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1RawCollect
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1MiddlePairs

@[expose] public section

/-! Specialize the literal middle pairs to the paid columns and
cofactors. The first denominator has a short prime-carry interface;
no complement, suffix product, or lifted coordinate is read here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open NormalizedTable IntegerPolyRootReplay IntegerPolyRootReplay.Packing
open VerticalCenter2Coefficients (prime_int_zero)

variable {R : Type*} [CommRing R]

theorem actual_center_one_middle_pairs_of_paid_reads (f : PointField→+*R) (g : R) :
    CenterOneMiddlePairFits g centerOneAllColumnResidues centerOnePaidRawExpr :=
  actual_center_one_middle_pairs_of_reads g centerOneAllColumnResidues
    (actual_center_one_all_entries f g) centerOnePaidRawExpr (actual_center_one_paid_raw_expr f g)

def centerOnePaidMiddleZ3Expr : Expr :=
  centerOneMiddleZ3 centerOneAllColumnResidues centerOnePaidRawExpr

theorem actual_center_one_paid_middle_z3_read (f : PointField→+*R) (g : R) :
    (archiveRawReducedDeck g (559:R) (1:R) 3).z=Packing.read g centerOnePaidMiddleZ3Expr :=
  (actual_center_one_middle_pairs_of_paid_reads f g).2.1

/-- A later carry may reduce this one denominator modulo 1031,
without requiring a root of the degree-33 complement. -/
theorem actual_center_one_paid_middle_z3_of_carry (f : PointField→+*R) (g : R) (r k : ZP)
    {B : ℕ} (check : equalCheck B centerOnePaidMiddleZ3Expr
      (.plus (.atom r) (.coeff 1031 (.atom k)))=true) :
    (archiveRawReducedDeck g (559:R) (1:R) 3).z=eval r g := by
  have read : Packing.read g centerOnePaidMiddleZ3Expr=eval r g := by
    simpa only [Packing.read,prime_int_zero f,zero_mul,add_zero] using eq_of_packed g check
  exact (actual_center_one_paid_middle_z3_read f g).trans read

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
