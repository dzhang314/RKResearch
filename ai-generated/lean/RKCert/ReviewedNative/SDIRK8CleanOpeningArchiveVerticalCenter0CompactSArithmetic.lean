module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0CompactSModelRead

@[expose] public section

/-! Two independent packed integer identities for the already
linked compact S expression and original cubic multiplier.
No lifted-head or terminal determinant theorem is claimed here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0MomentModel
open SmallProjectiveCubicCut
open NormalizedTable (PointField)
open VerticalCenter0Model (centerZeroCubic)
open VerticalCenter0R2 (orientedMonic oriented_center_zero_monic_root)
open VerticalCenter2Coefficients (prime_int_zero)
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

variable {F : Type*} [CommRing F]

def compactSRemainder : ZP := [380, 368, 304]
def projectedHeadMu : ZP := [271, 222, 442]
private def sQuotient : ZP := [638, 155, 864, 719, 177, 681, 608, 742, 428, 223, 97, 965, 143, 772, 682, 909, 887, 504]
private def sCarry : ZP := [-350, -503, -751, -1003, -12437468988222244886833319920978175045361142870544038928949945547, 1075239543048699014825430365744011186703995843961987486520503995732, -41560102535039538226175811144572327315333506349224253440909503612074, 948772312887891784264490404387869160502070087978811554149620103590147, -14222505605775075478557361168336830583810302602697306332934884983090257, 147047665629563870279159723823522831180499277237803798245183783361611695, -1069844774016236732494149206653422487586015555665666424079063096855486456, 5469400088542208354532319002641098575300858575374939085626998917803650684, -19154254714708598011070052402111076165868555136931351188305280326491395091, 42984087425693135862219765723656826609503910175350492284874272203880461758, -51516918433071347466823990530048802540528123145722768155509833889334193121, 9969027334422476108532242463562835225225218384459697706179418729876369502, 29499326540917304796870934558050219637662188704147425065603803295327801270, 20255497429198815075628291807138674711389985590235148672221790375053627019, -36931161779905349279958698646708845420291987134368266885476853147708115839, -29779139460865242537338882219663298397299512227662322522861710157419927793, -11243443750325702074217815930446016262489062615093691443420450523052122184]
private def unitQuotient : ZP := [31, 729, 76]
private def unitCarry : ZP := [-17, -25990, -46237, -82697, -57167, -33364]

private def sRhs : Expr :=
  .plus (.atom compactSRemainder) (.plus (.times (.atom orientedMonic) (.atom sQuotient))
    (.coeff 1031 (.atom sCarry)))

private def scaledSLhs : Expr :=
  .times (.coeff (-256) (.times (.atom [0,1]) (.atom compactSRemainder))) (.atom projectedHeadMu)

private def scaledSRhs : Expr :=
  .plus (.atom [12]) (.plus (.times (.atom orientedMonic) (.atom unitQuotient))
    (.coeff 1031 (.atom unitCarry)))

private theorem compact_s_carry_check :
    equalCheck 7588550360256754183279148073529370729071901715047420004889892225542594864082845696 compactSExpr sRhs=true := by decide

private theorem scaled_s_carry_check :
    equalCheck 1073741824 scaledSLhs scaledSRhs=true := by decide

/-- Remainder of the original compact expression itself,
not just of another polynomial with the same sampled values. -/
theorem read_compact_S_mod_cubic (f : PointField→+*F) (x : F)
    (root : centerZeroCubic (559:F) x=0) :
    Packing.read x compactSExpr=IntegerPolyRootReplay.eval compactSRemainder x := by
  have h : Packing.read x compactSExpr=Packing.read x sRhs :=
    eq_of_packed x compact_s_carry_check
  have zero := oriented_center_zero_monic_root f x root
  have rhs : Packing.read x sRhs=IntegerPolyRootReplay.eval compactSRemainder x := by
    simp only [sRhs,Packing.read,zero,prime_int_zero f,zero_mul,add_zero]
  exact h.trans rhs

/-- The old multiplier makes the signed, scaled scalar exactly 12
at every root of the actual oriented cubic. No division by x. -/
theorem read_scaled_compact_S_mul_mu (f : PointField→+*F) (x : F)
    (root : centerZeroCubic (559:F) x=0) :
    ((-256:F)*x*Packing.read x compactSExpr)*IntegerPolyRootReplay.eval projectedHeadMu x=12 := by
  rw [read_compact_S_mod_cubic f x root]
  have xEval : IntegerPolyRootReplay.eval [0,1] x=x := by simp [IntegerPolyRootReplay.eval]
  have twelve : IntegerPolyRootReplay.eval [12] x=(12:F) := by simp [IntegerPolyRootReplay.eval]
  have zero := oriented_center_zero_monic_root f x root
  calc
    _ = Packing.read x scaledSLhs := by
      simp only [scaledSLhs,Packing.read,xEval,Int.cast_ofNat,Int.cast_neg,mul_assoc]
    _ = Packing.read x scaledSRhs := eq_of_packed x scaled_s_carry_check
    _ = 12 := by
      simp only [scaledSRhs,Packing.read,twelve,zero,prime_int_zero f,zero_mul,add_zero]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0MomentModel
