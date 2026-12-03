module

public import RKCert.ReviewedNative.SDIRK8SignedSevenInteger1
public import RKCert.ReviewedNative.SDIRK8SignedSevenRows1
public import RKCert.ReviewedNative.SDIRK8SignedSevenConstraint1
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.SignedNodal
open ThreeClocks DepthEight.ShortFace DepthEight.LostHead OrientedPencil IntegerPolyRootReplay IntegerPolyRootReplay.Packing

variable {K : Type*} [Field K] [CharZero K]

theorem impossible1 (g y m : K) (ng : g≠0) (big : rawM g (g*1) (g*y)=0)
    (f : eval pencilThree1 g=0 ∨ eval pencilTwelve1 g=0)
    (middle : stamp1 g (g*1) (g*y)=m*rawD g (g*1) (g*y))
    (original : beta g (g*y)*read7 g (g*1) (g*y) (2*g) m=0) : False := by
  have prod0:=pair1S_0 g y
  have prod1:=pair1S_1 g y
  change 161280*stamp1 g (g*1) (g*y)=g^6*(input p1S g y 1) at prod1
  have mixed : g^6*((input p1S g y 1)-m*(input p1S g y 0))=0:=by
    linear_combination -prod1+m*prod0+161280*middle
  have mid:=sub_eq_zero.mp ((mul_eq_zero.mp mixed).resolve_left (pow_ne_zero _ ng))
  have H:=homogeneous_paid g (g*1) y (2*g) (input p1S g y 0) (input p1S g y 1) m ng mid original
  rw [scaled_constraint1] at H
  have hz:=(mul_eq_zero.mp H).resolve_left (by norm_num : (7168:K)≠0)
  change hor10 y (values g constraint1)=0 at hz
  have mass:=mass1 g y
  rw [big,mul_zero] at mass
  have hm:=(mul_eq_zero.mp mass.symm).resolve_left (pow_ne_zero 6 ng)
  have zz : hor10 y (values g zeroSeq)=0:=by simp [hor10,values,zeroSeq,eval]
  have iden:=original_sum g y m1 mult1 constraint1 lift1 zeroSeq zeroSeq target1
    (fun i=>eq_of_packed g (bez_rows1 i))
  rw [hm,hz,zz,zero_mul,zero_mul,zero_mul,add_zero,add_zero] at iden
  exact target_impossible1 g iden.symm f

end RKResearch.Certified.Graded.DepthNine.SignedNodal
