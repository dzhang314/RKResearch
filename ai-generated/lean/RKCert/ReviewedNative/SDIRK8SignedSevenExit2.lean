module

public import RKCert.ReviewedNative.SDIRK8SignedSevenInteger2
public import RKCert.ReviewedNative.SDIRK8SignedSevenRows2
public import RKCert.ReviewedNative.SDIRK8SignedSevenConstraint2
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.SignedNodal
open ThreeClocks DepthEight.ShortFace DepthEight.LostHead OrientedPencil IntegerPolyRootReplay IntegerPolyRootReplay.Packing

variable {K : Type*} [Field K] [CharZero K]

theorem impossible2 (g y m : K) (ng : g≠0) (big : rawM g (g*2) (g*y)=0)
    (f : eval pencilThree2 g=0 ∨ eval pencilTwelve2 g=0)
    (middle : stamp1 g (g*2) (g*y)=m*rawD g (g*2) (g*y))
    (original : beta g (g*y)*read7 g (g*2) (g*y) g m=0) : False := by
  have prod0:=pair2S_0 g y
  have prod1:=pair2S_1 g y
  change 161280*stamp1 g (g*2) (g*y)=g^6*(input p2S g y 1) at prod1
  have mixed : g^6*((input p2S g y 1)-m*(input p2S g y 0))=0:=by
    linear_combination -prod1+m*prod0+161280*middle
  have mid:=sub_eq_zero.mp ((mul_eq_zero.mp mixed).resolve_left (pow_ne_zero _ ng))
  have H:=homogeneous_paid g (g*2) y g (input p2S g y 0) (input p2S g y 1) m ng mid original
  rw [scaled_constraint2] at H
  have hz:=(mul_eq_zero.mp H).resolve_left (by norm_num : (3211264:K)≠0)
  change hor10 y (values g constraint2)=0 at hz
  have mass:=mass2 g y
  rw [big,mul_zero] at mass
  have hm:=(mul_eq_zero.mp mass.symm).resolve_left (pow_ne_zero 6 ng)
  have zz : hor10 y (values g zeroSeq)=0:=by simp [hor10,values,zeroSeq,eval]
  have iden:=original_sum g y m2 mult2 constraint2 lift2 zeroSeq zeroSeq target2
    (fun i=>eq_of_packed g (bez_rows2 i))
  rw [hm,hz,zz,zero_mul,zero_mul,zero_mul,add_zero,add_zero] at iden
  exact target_impossible2 g iden.symm f

end RKResearch.Certified.Graded.DepthNine.SignedNodal
