module
public import RKCert.NearOrder.ThirteenFixedData
public section
open RKResearch.Certified.RationalBallSecant Expr RKCert.NearOrder.ThirteenBallModel
#print axioms exists_fixedPoint_of_lip
#print axioms newton_fixed_is_root
#print axioms FixedBall.enclose_sound
#print axioms FixedBall.mul_eq_enclose
#print axioms FixedBall.mul_sound
#print axioms fixedValue_sound
#print axioms fixedSecant_sound
#print axioms fixedCorrection_sound
#print axioms fixedEval_lipschitz
#print axioms fixed_preconditioner_injective
#print axioms exists_root_of_fixedBall_no_inverse
#print axioms fixedNewtonTable_getElem
#print axioms checkSlope_sound
#print axioms checkCorrection_sound
#print axioms exists_root_of_fixedChecks
#print axioms certificate_realization
