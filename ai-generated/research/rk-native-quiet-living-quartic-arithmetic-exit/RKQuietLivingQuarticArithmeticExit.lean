module

public import RKQuietLivingQuarticNorm1
public import RKQuietLivingQuarticNorm2
public import RKQuietLivingQuarticNormBezout

@[expose] public section

/-! # Exact arithmetic excludes both normalized dormant quartic systems -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen.QuietLivingQuartic
open RKResearch.Certified.Arithmetic

open IntegerBivariateTape

theorem nonunit_clock_common_evaluation_false {R : Type*} [CommRing R] [CharZero R] {x y : R}
    (f : evaluate x y gateF=0) (p : evaluate x y gateP=0)
    (q : evaluate x y gateQ=0) : False :=
  norm_common_evaluation_false (norm1_evaluation_zero f p) (norm2_evaluation_zero f q)

#print axioms nonunit_clock_common_evaluation_false

end RKResearch.Certified.Graded.ERK12.WidthEighteen.QuietLivingQuartic
