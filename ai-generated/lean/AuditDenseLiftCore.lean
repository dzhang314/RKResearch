module

import RKCert.ReviewedNative.Chronological.DenseJacobian
import RKCert.ReviewedNative.Chronological.DenseInterpolation
import RKCert.ReviewedNative.Chronological.GradedRecurrence
import RKCert.ReviewedNative.Chronological.GradedBridge
import RKCert.ReviewedNative.Chronological.DenseProbe
import RKCert.ReviewedNative.Chronological.DenseStageProgram
import RKCert.ReviewedNative.Chronological.DenseCircuit
import RKCert.ReviewedNative.Chronological.DenseAdjoint
import RKCert.ReviewedNative.Chronological.DenseLinear
import RKCert.ReviewedNative.Chronological.DenseTranspose
import RKCert.ReviewedNative.Chronological.DenseEndpointWeights
import RKCert.ReviewedNative.Chronological.DenseReflectedAppend
import RKCert.ReviewedNative.Chronological.DenseAsymptotic

#print axioms RKResearch.Certified.Graded.TreeCoordinate.mem_treesUpTo
#print axioms RKResearch.Certified.Graded.TreeCoordinate.field_congr_below
#print axioms RKResearch.Certified.Graded.TreeCoordinate.restrictedField_extend
#print axioms RKResearch.Certified.Graded.TreeCoordinate.differential_add
#print axioms RKResearch.Certified.Graded.TreeCoordinate.differential_smul
#print axioms RKResearch.Certified.Graded.TreeCoordinate.differential_mem_ideal
#print axioms RKResearch.Certified.Graded.TreeCoordinate.field_taylor
#print axioms RKResearch.Certified.Graded.TreeCoordinate.field_stage
#print axioms RKResearch.Certified.Graded.TreeCoordinate.stage_unique
#print axioms RKResearch.Certified.Graded.TreeCoordinate.field_exact
#print axioms RKResearch.Certified.Graded.TreeCoordinate.exactCurve_integral
#print axioms RKResearch.Certified.Graded.TreeCoordinate.exactCurve_eval_one
#print axioms RKResearch.Certified.Graded.TreeCoordinate.hasOrder_iff_endpoint
#print axioms RKResearch.Certified.Graded.SquareCircuit.pathWord_length
#print axioms RKResearch.Certified.Graded.SquareCircuit.modelWord_append'
#print axioms RKResearch.Certified.Graded.SquareCircuit.modelWord_clock_power
#print axioms RKResearch.Certified.Graded.SquareCircuit.pathWord_alternating
#print axioms RKResearch.Certified.Graded.SquareCircuit.mix_commutes
#print axioms RKResearch.Certified.Graded.SquareCircuit.mix_mul
#print axioms RKResearch.Certified.Graded.SquareCircuit.graded_path_exact
#print axioms RKResearch.Certified.Graded.SquareCircuit.graded_vector_path_exact
#print axioms RKResearch.Certified.Graded.SquareCircuit.graded_expansion_exact
#print axioms RKResearch.Certified.Graded.SquareCircuit.coefficientTerms_zero
#print axioms RKResearch.Certified.Graded.SquareCircuit.pathGrade_append
#print axioms RKResearch.Certified.Graded.SquareCircuit.coefficientTerms_grade
#print axioms RKResearch.Certified.Graded.SquareCircuit.pathWord_append_single
#print axioms RKResearch.Certified.Graded.SquareCircuit.pathMatrix_append
#print axioms RKResearch.Certified.Graded.SquareCircuit.linearWord_apply
#print axioms RKResearch.Certified.Graded.SquareCircuit.linearWord_append
#print axioms RKResearch.Certified.Graded.SquareCircuit.coeffStep_add
#print axioms RKResearch.Certified.Graded.SquareCircuit.coeffStep_zero
#print axioms RKResearch.Certified.Graded.SquareCircuit.linearWord_clock_independent
#print axioms RKResearch.Certified.Graded.SquareCircuit.termValue_single
#print axioms RKResearch.Certified.Graded.SquareCircuit.termValue_append
#print axioms RKResearch.Certified.Graded.SquareCircuit.coeffStep_list_sum
#print axioms RKResearch.Certified.Graded.SquareCircuit.map_linear_list_sum
#print axioms RKResearch.Certified.Graded.SquareCircuit.sum_map_flatMap'
#print axioms RKResearch.Certified.Graded.SquareCircuit.expansionCoefficient_rec
#print axioms RKResearch.Certified.Graded.SquareCircuit.expansionCoefficient_unique
#print axioms RKResearch.Certified.Graded.SquareCircuit.decode_mix
#print axioms RKResearch.Certified.Graded.SquareCircuit.decode_list_sum
#print axioms RKResearch.Certified.Graded.SquareCircuit.expansionCoefficient_transfer
#print axioms RKResearch.Certified.Graded.SquareCircuit.expansion_solves
#print axioms RKResearch.Certified.Graded.SquareCircuit.linearWord_matrix
#print axioms RKResearch.Certified.Graded.SquareCircuit.linearWord_site_power
#print axioms RKResearch.Certified.Graded.SquareCircuit.linearWord_time_power
#print axioms RKResearch.Certified.Graded.SquareCircuit.coeffStep_site
#print axioms RKResearch.Certified.Graded.SquareCircuit.coeffStep_time
#print axioms RKResearch.Certified.Graded.SquareCircuit.graded_linear_solve
#print axioms RKResearch.Certified.Graded.DenseLift.graded_zero
#print axioms RKResearch.Certified.Graded.DenseLift.graded_one
#print axioms RKResearch.Certified.Graded.DenseLift.TimeGraded.add
#print axioms RKResearch.Certified.Graded.DenseLift.TimeGraded.mul
#print axioms RKResearch.Certified.Graded.DenseLift.graded_field
#print axioms RKResearch.Certified.Graded.DenseLift.graded_differential
#print axioms RKResearch.Certified.Graded.DenseLift.graded_rhs
#print axioms RKResearch.Certified.Graded.DenseLift.timeLift_coeff
#print axioms RKResearch.Certified.Graded.DenseLift.timeLift_monomial
#print axioms RKResearch.Certified.Graded.DenseLift.timeLift_add
#print axioms RKResearch.Certified.Graded.DenseLift.timeLift_sub
#print axioms RKResearch.Certified.Graded.DenseLift.agree_iff_dvd
#print axioms RKResearch.Certified.Graded.DenseLift.Agree.timeLift
#print axioms RKResearch.Certified.Graded.DenseLift.Agree.add
#print axioms RKResearch.Certified.Graded.DenseLift.Agree.mul
#print axioms RKResearch.Certified.Graded.DenseLift.graded_primitive
#print axioms RKResearch.Certified.Graded.DenseLift.trajectory_graded
#print axioms RKResearch.Certified.Graded.DenseLift.field_trajectory
#print axioms RKResearch.Certified.Graded.DenseLift.trajectory_integral
#print axioms RKResearch.Certified.Graded.DenseLift.rhs_taylor
#print axioms RKResearch.Certified.Graded.DenseLift.timeEval_coeff
#print axioms RKResearch.Certified.Graded.DenseLift.timeEval_field
#print axioms RKResearch.Certified.Graded.DenseLift.timeEval_step
#print axioms RKResearch.Certified.Graded.DenseLift.Agree.trans
#print axioms RKResearch.Certified.Graded.DenseLift.Agree.symm
#print axioms RKResearch.Certified.Graded.DenseLift.Agree.mono
#print axioms RKResearch.Certified.Graded.DenseLift.Agree.sub
#print axioms RKResearch.Certified.Graded.DenseLift.agree_refl
#print axioms RKResearch.Certified.Graded.DenseLift.agree_step
#print axioms RKResearch.Certified.Graded.DenseLift.agree_field
#print axioms RKResearch.Certified.Graded.DenseLift.predictor_graded
#print axioms RKResearch.Certified.Graded.DenseLift.graded_time_derivative
#print axioms RKResearch.Certified.Graded.DenseLift.trajectory_derivative
#print axioms RKResearch.Certified.Graded.DenseLift.predictor_residual
#print axioms RKResearch.Certified.Graded.DenseLift.extend_add
#print axioms RKResearch.Certified.Graded.DenseLift.extend_smul
#print axioms RKResearch.Certified.Graded.DenseLift.differential_congr_below
#print axioms RKResearch.Certified.Graded.DenseLift.restrictedDifferential_extend
#print axioms RKResearch.Certified.Graded.DenseLift.jacobian_action
#print axioms RKResearch.Certified.Graded.DenseLift.jacobian_entry
#print axioms RKResearch.Certified.Graded.DenseLift.restrictedTaylor
#print axioms RKResearch.Certified.Graded.DenseLift.extend_graded
#print axioms RKResearch.Certified.Graded.DenseLift.jacobian_graded
#print axioms RKResearch.Certified.Graded.DenseLift.jacobian_rhs_graded
#print axioms RKResearch.Certified.Graded.DenseLift.interpolationOp_degree
#print axioms RKResearch.Certified.Graded.DenseLift.interpolationOp_exact
#print axioms RKResearch.Certified.Graded.DenseLift.interpolation_degree
#print axioms RKResearch.Certified.Graded.DenseLift.interpolation_rhs_agree
#print axioms RKResearch.Certified.Graded.DenseLift.interpolated_residual_valuation
#print axioms RKResearch.Certified.Graded.DenseLift.timePrimitive_derivative
#print axioms RKResearch.Certified.Graded.DenseLift.dense_correction_equation
#print axioms RKResearch.Certified.Graded.DenseLift.shifted_coeff_mul
#print axioms RKResearch.Certified.Graded.DenseLift.list_finRange_sum
#print axioms RKResearch.Certified.Graded.DenseLift.coefficient_time_expansion
#print axioms RKResearch.Certified.Graded.DenseLift.coefficient_site_expansion
#print axioms RKResearch.Certified.Graded.DenseLift.gradedMatrix
#print axioms RKResearch.Certified.Graded.DenseLift.StrictGrade
#print axioms RKResearch.Certified.Graded.DenseLift.model_shifted_rec
#print axioms RKResearch.Certified.Graded.DenseLift.siteLift
#print axioms RKResearch.Certified.Graded.DenseLift.siteLift_coeff
#print axioms RKResearch.Certified.Graded.DenseLift.siteMix
#print axioms RKResearch.Certified.Graded.DenseLift.siteMix_coeff
#print axioms RKResearch.Certified.Graded.DenseLift.site_shifted_rec
#print axioms RKResearch.Certified.Graded.DenseLift.shifted_polynomial_solve
#print axioms RKResearch.Certified.Graded.DenseLift.strict_step_jacobian
#print axioms RKResearch.Certified.Graded.DenseLift.agree_sum
#print axioms RKResearch.Certified.Graded.DenseLift.correction_to_matrix
#print axioms RKResearch.Certified.Graded.DenseLift.step_jacobian_action
#print axioms RKResearch.Certified.Graded.DenseLift.dense_model_matrix_equation
#print axioms RKResearch.Certified.Graded.DenseLift.timeEval_agree
#print axioms RKResearch.Certified.Graded.DenseLift.timeEval_differential
#print axioms RKResearch.Certified.Graded.DenseLift.constTime
#print axioms RKResearch.Certified.Graded.DenseLift.timeEval_constTime
#print axioms RKResearch.Certified.Graded.DenseLift.site_jacobian_action
#print axioms RKResearch.Certified.Graded.DenseLift.probePerturbation
#print axioms RKResearch.Certified.Graded.DenseLift.ProbeEquation
#print axioms RKResearch.Certified.Graded.DenseLift.probe_perturbation_valuation
#print axioms RKResearch.Certified.Graded.DenseLift.probe_valuation
#print axioms RKResearch.Certified.Graded.DenseLift.actualProbes
#print axioms RKResearch.Certified.Graded.DenseLift.actualProbes_equation
#print axioms RKResearch.Certified.Graded.DenseLift.probe_matrix_equation
#print axioms RKResearch.Certified.Graded.DenseLift.siteDecode
#print axioms RKResearch.Certified.Graded.DenseLift.siteDecode_coeff
#print axioms RKResearch.Certified.Graded.DenseLift.integrated_residual_degree
#print axioms RKResearch.Certified.Graded.DenseLift.dense_probe_correction
#print axioms RKResearch.Certified.Graded.DenseLift.weighted
#print axioms RKResearch.Certified.Graded.DenseLift.weighted_coeff
#print axioms RKResearch.Certified.Graded.DenseLift.weighted_timeLift
#print axioms RKResearch.Certified.Graded.DenseLift.weighted_siteLift
#print axioms RKResearch.Certified.Graded.DenseLift.weighted_timeEval
#print axioms RKResearch.Certified.Graded.DenseLift.weighted_weight_sub
#print axioms RKResearch.Certified.Graded.DenseLift.weighted_value_sub
#print axioms RKResearch.Certified.Graded.DenseLift.weighted_sum_type
#print axioms RKResearch.Certified.Graded.DenseLift.StageBank
#print axioms RKResearch.Certified.Graded.DenseLift.stageBank_weight
#print axioms RKResearch.Certified.Graded.DenseLift.stageBank_append
#print axioms RKResearch.Certified.Graded.DenseLift.canonicalBank
#print axioms RKResearch.Certified.Graded.DenseLift.canonicalBank_eq
#print axioms RKResearch.Certified.Graded.DenseLift.weighted_bank_homogeneous
#print axioms RKResearch.Certified.Graded.DenseLift.timeCut
#print axioms RKResearch.Certified.Graded.DenseLift.timeCut_coeff
#print axioms RKResearch.Certified.Graded.DenseLift.timeCut_degree
#print axioms RKResearch.Certified.Graded.DenseLift.timeCut_exact
#print axioms RKResearch.Certified.Graded.DenseLift.timeCut_zero
#print axioms RKResearch.Certified.Graded.DenseLift.timeCut_trajectory
#print axioms RKResearch.Certified.Graded.DenseLift.interpolationWeights
#print axioms RKResearch.Certified.Graded.DenseLift.interpolate_weighted
#print axioms RKResearch.Certified.Graded.DenseLift.siteMix_weighted
#print axioms RKResearch.Certified.Graded.DenseLift.siteLift_sub
#print axioms RKResearch.Certified.Graded.DenseLift.siteMix_sub
#print axioms RKResearch.Certified.Graded.DenseLift.siteDecode_sub
#print axioms RKResearch.Certified.Graded.DenseLift.siteDecode_weighted
#print axioms RKResearch.Certified.Graded.DenseLift.denseAppendMatrix
#print axioms RKResearch.Certified.Graded.DenseLift.denseAppendWeights
#print axioms RKResearch.Certified.Graded.DenseLift.denseAppendWeights_degree
#print axioms RKResearch.Certified.Graded.DenseLift.denseAppendWeights_zero
#print axioms RKResearch.Certified.Graded.DenseLift.denseAppend_realization
#print axioms RKResearch.Certified.Graded.DenseLift.DenseOrder
#print axioms RKResearch.Certified.Graded.DenseLift.denseOrder_agree
#print axioms RKResearch.Certified.Graded.DenseLift.weighted_degree
#print axioms RKResearch.Certified.Graded.DenseLift.denseOrder_hasOrder
#print axioms RKResearch.Certified.Graded.DenseLift.denseAppend_order
#print axioms RKResearch.Certified.Graded.DenseLift.pull_mulVec
#print axioms RKResearch.Certified.Graded.DenseLift.pull_matrixWord
#print axioms RKResearch.Certified.Graded.DenseLift.pull_diagonal
#print axioms RKResearch.Certified.Graded.DenseLift.pull_weight
#print axioms RKResearch.Certified.Graded.DenseLift.pull_denseOrder
#print axioms RKResearch.Certified.Graded.DenseLift.coordFin
#print axioms RKResearch.Certified.Graded.DenseLift.coordFin_strictMono
#print axioms RKResearch.Certified.Graded.DenseLift.exists_fin_real_circuit
#print axioms RKResearch.Certified.Graded.DenseLift.denseFinEquiv
#print axioms RKResearch.Certified.Graded.DenseLift.denseAppend_erk
#print axioms RKResearch.Certified.Graded.DenseLift.ValidDense
#print axioms RKResearch.Certified.Graded.DenseLift.validDense_zero
#print axioms RKResearch.Certified.Graded.DenseLift.validDense_append
#print axioms RKResearch.Certified.Graded.DenseLift.validDense_step
#print axioms RKResearch.Certified.Graded.DenseLift.validDense_square_lift
#print axioms RKResearch.Certified.Graded.DenseLift.denseJump
#print axioms RKResearch.Certified.Graded.DenseLift.denseJump_bounds
#print axioms RKResearch.Certified.Graded.DenseLift.denseDimension
#print axioms RKResearch.Certified.Graded.DenseLift.denseDimension_budget
#print axioms RKResearch.Certified.Graded.DenseLift.denseLiftCost
#print axioms RKResearch.Certified.Graded.DenseLift.denseCost
#print axioms RKResearch.Certified.Graded.DenseLift.DenseExists
#print axioms RKResearch.Certified.Graded.DenseLift.DenseExists.cast
#print axioms RKResearch.Certified.Graded.DenseLift.exists_validDense_cost
#print axioms RKResearch.Certified.Graded.DenseLift.exists_erk_denseCost

-- Polynomial adjoint endpoint reduction.
#print axioms RKResearch.Certified.Graded.DenseLift.reflectOp
#print axioms RKResearch.Certified.Graded.DenseLift.timeReflect
#print axioms RKResearch.Certified.Graded.DenseLift.timeReflect_coeff
#print axioms RKResearch.Certified.Graded.DenseLift.timeReflect_grade
#print axioms RKResearch.Certified.Graded.DenseLift.timeReflect_eval
#print axioms RKResearch.Certified.Graded.DenseLift.timeReflect_mul
#print axioms RKResearch.Certified.Graded.DenseLift.timeReflect_derivative
#print axioms RKResearch.Certified.Graded.DenseLift.timeDerivative_mul
#print axioms RKResearch.Certified.Graded.DenseLift.agree_zero_mul
#print axioms RKResearch.Certified.Graded.DenseLift.timeIntegral_derivative
#print axioms RKResearch.Certified.Graded.DenseLift.timeLift_sum
#print axioms RKResearch.Certified.Graded.DenseLift.timeDerivative_pair
#print axioms RKResearch.Certified.Graded.DenseLift.adjoint_cancel
#print axioms RKResearch.Certified.Graded.DenseLift.adjoint_derivative
#print axioms RKResearch.Certified.Graded.DenseLift.adjoint_endpoint
#print axioms RKResearch.Certified.Graded.DenseLift.timeReflect_involutive
#print axioms RKResearch.Certified.Graded.DenseLift.timeReflect_agree
#print axioms RKResearch.Certified.Graded.DenseLift.timeReflect_sum
#print axioms RKResearch.Certified.Graded.DenseLift.reflected_adjoint_residual
#print axioms RKResearch.Certified.Graded.DenseLift.reflected_endpoint

-- DenseLinear
#print axioms RKResearch.Certified.Graded.DenseLift.wordTree
#print axioms RKResearch.Certified.Graded.DenseLift.wordTree_order
#print axioms RKResearch.Certified.Graded.DenseLift.wordTree_matrix
#print axioms RKResearch.Certified.Graded.DenseLift.wordTree_model
#print axioms RKResearch.Certified.Graded.DenseLift.denseSlopeDecode
#print axioms RKResearch.Certified.Graded.DenseLift.constantEncode
#print axioms RKResearch.Certified.Graded.DenseLift.denseSlope_tree
#print axioms RKResearch.Certified.Graded.DenseLift.matrixWord_smul
#print axioms RKResearch.Certified.Graded.DenseLift.modelWord_smul
#print axioms RKResearch.Certified.Graded.DenseLift.denseSlope_circuit
#print axioms RKResearch.Certified.Graded.DenseLift.strict_mul_agree
#print axioms RKResearch.Certified.Graded.DenseLift.picard_agree
#print axioms RKResearch.Certified.Graded.DenseLift.linearSlopeOp
#print axioms RKResearch.Certified.Graded.DenseLift.linearSlope_contract
#print axioms RKResearch.Certified.Graded.DenseLift.linearSlope
#print axioms RKResearch.Certified.Graded.DenseLift.linearSlope_equation
#print axioms RKResearch.Certified.Graded.DenseLift.linearSiteOp
#print axioms RKResearch.Certified.Graded.DenseLift.linearSite_contract
#print axioms RKResearch.Certified.Graded.DenseLift.linearSite
#print axioms RKResearch.Certified.Graded.DenseLift.linearSite_equation
#print axioms RKResearch.Certified.Graded.DenseLift.constantEncode_lift
#print axioms RKResearch.Certified.Graded.DenseLift.denseSlope_coeff
#print axioms RKResearch.Certified.Graded.DenseLift.denseLinear_origin
#print axioms RKResearch.Certified.Graded.DenseLift.denseLinear_order
#print axioms RKResearch.Certified.Graded.DenseLift.reflected_strictGrade
#print axioms RKResearch.Certified.Graded.DenseLift.reflected_dense_endpoint

-- DenseTranspose
#print axioms RKResearch.Certified.Graded.DenseLift.stepAgree_sum
#print axioms RKResearch.Certified.Graded.DenseLift.discrete_adjoint

-- Endpoint scalar weight pairing.
#print axioms RKResearch.Certified.Graded.DenseLift.timeIntegral
#print axioms RKResearch.Certified.Graded.DenseLift.timeIntegral_sum
#print axioms RKResearch.Certified.Graded.DenseLift.timeIntegral_add
#print axioms RKResearch.Certified.Graded.DenseLift.timeLift_constTime_mul
#print axioms RKResearch.Certified.Graded.DenseLift.timeIntegral_constTime_mul
#print axioms RKResearch.Certified.Graded.DenseLift.integralWeight
#print axioms RKResearch.Certified.Graded.DenseLift.adjointEncode
#print axioms RKResearch.Certified.Graded.DenseLift.encode_residual
#print axioms RKResearch.Certified.Graded.DenseLift.timeReflect_const
#print axioms RKResearch.Certified.Graded.DenseLift.timeIntegral_reflected_weighted
#print axioms RKResearch.Certified.Graded.DenseLift.endpoint_probe_pairing

-- Complete reflected endpoint stage construction.
#print axioms RKResearch.Certified.Graded.DenseLift.reverseMatrix
#print axioms RKResearch.Certified.Graded.DenseLift.reverseMatrix_erk
#print axioms RKResearch.Certified.Graded.DenseLift.reverseClock
#print axioms RKResearch.Certified.Graded.DenseLift.reverseEncode
#print axioms RKResearch.Certified.Graded.DenseLift.reverseEncode_siteLift
#print axioms RKResearch.Certified.Graded.DenseLift.reverseMatrix_siteMix
#print axioms RKResearch.Certified.Graded.DenseLift.reverse_sum
#print axioms RKResearch.Certified.Graded.DenseLift.sumDecode
#print axioms RKResearch.Certified.Graded.DenseLift.sumDecode_primitive
#print axioms RKResearch.Certified.Graded.DenseLift.sumDecode_endpoint
#print axioms RKResearch.Certified.Graded.DenseLift.timeDerivative_primitive
#print axioms RKResearch.Certified.Graded.DenseLift.exactTrajectory_zero
#print axioms RKResearch.Certified.Graded.DenseLift.reflected_probe_correction
#print axioms RKResearch.Certified.Graded.DenseLift.reflectedAppend_order
#print axioms RKResearch.Certified.Graded.DenseLift.sharpCost
#print axioms RKResearch.Certified.Graded.DenseLift.exists_erk_sharpCost

-- Sharp asymptotic arithmetic and matching bracket.
#print axioms RKResearch.Certified.Graded.DenseLift.sqrt_nat_floor
#print axioms RKResearch.Certified.Graded.DenseLift.denseJump_large
#print axioms RKResearch.Certified.Graded.DenseLift.denseDimension_le
#print axioms RKResearch.Certified.Graded.DenseLift.densePotential
#print axioms RKResearch.Certified.Graded.DenseLift.densePotential_nonneg
#print axioms RKResearch.Certified.Graded.DenseLift.densePotential_mono
#print axioms RKResearch.Certified.Graded.DenseLift.denseLiftCost_potential
#print axioms RKResearch.Certified.Graded.DenseLift.denseTail
#print axioms RKResearch.Certified.Graded.DenseLift.denseCost_potential
#print axioms RKResearch.Certified.Graded.DenseLift.halfPotential
#print axioms RKResearch.Certified.Graded.DenseLift.sharpCost_potential
#print axioms RKResearch.Certified.Graded.DenseLift.sharpCost_asymptotic
#print axioms RKResearch.Certified.Graded.DenseLift.rk_sharp_upper_real
#print axioms RKResearch.Certified.Graded.DenseLift.rk_sharp_bracket

-- Generalization to ordered fields satisfying polynomial IVT.
#print axioms RKResearch.Certified.Graded.DenseLift.exists_fin_circuit_ivt
#print axioms RKResearch.Certified.Graded.DenseLift.validDense_square_lift_ivt
#print axioms RKResearch.Certified.Graded.DenseLift.DenseExistsOver
#print axioms RKResearch.Certified.Graded.DenseLift.DenseExistsOver.cast
#print axioms RKResearch.Certified.Graded.DenseLift.exists_validDense_cost_ivt
#print axioms RKResearch.Certified.Graded.DenseLift.exists_erk_sharpCost_ivt
#print axioms RKResearch.Certified.Graded.DenseLift.rk_sharp_upper_ivt
#print axioms RKResearch.Certified.Graded.DenseLift.rk_sharp_bracket_ivt

#print axioms RKResearch.Certified.Graded.DenseLift.FinCircuitProvider

#print axioms RKResearch.Certified.Graded.DenseLift.validDense_square_lift_of_provider

#print axioms RKResearch.Certified.Graded.DenseLift.exists_validDense_cost_of_provider

#print axioms RKResearch.Certified.Graded.DenseLift.exists_erk_sharpCost_of_provider

#print axioms RKResearch.Certified.Graded.DenseLift.rk_sharp_upper_of_provider

#print axioms RKResearch.Certified.Graded.DenseLift.rk_sharp_bracket_of_provider
#print axioms RKResearch.Certified.Graded.DenseLift.liftCost_potential_scaled
