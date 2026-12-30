module
public import RKCert.NearOrder.ThirteenBallModel
public import RKCert.ReviewedNative.RationalBallExample
public section
open RKResearch.Certified.RationalBallSecant Expr RKCert.NearOrder.ThirteenBallModel
#print axioms Ball.point_contains
#print axioms Ball.add_contains
#print axioms Ball.neg_contains
#print axioms Ball.mul_contains
#print axioms Ball.abs_le_mag
#print axioms eval_compact
#print axioms value_sound
#print axioms secant_sound
#print axioms secant_identity
#print axioms eval_cast_rat
#print axioms eval_sumExpr
#print axioms eval_newton
#print axioms inUniformBox_iff
#print axioms eval_lipschitz
#print axioms exists_fixedPoint_of_ball
#print axioms exists_root_of_ball
#print axioms treeAt_mem
#print axioms mem_treeAt
#print axioms eval_stage
#print axioms eval_residual
#print axioms realization
#print axioms exists_sqrt_two_ball
