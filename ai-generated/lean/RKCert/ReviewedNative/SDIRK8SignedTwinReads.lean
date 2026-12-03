module

public import RKCert.ReviewedNative.GradedSignedRearWindow
public import RKCert.ReviewedNative.SDIRK8SignedHeadIdentities
public import RKCert.ReviewedNative.SDIRK8SignedFourthProgram

@[expose] public section
namespace RKResearch.Certified.Graded.RearRead
variable {I K : Type*} [Fintype I] [Field K]

def rearShift (A : Matrix I I K) (g : K) (i : I) : K:=1-g-nodes A i

namespace TwinWindow
variable {A : Matrix I I K} {b : I→K} {g a c p q r : K} {z u v k : I}
variable (W : TwinWindow (reverseStep A g) z u v k a c p q r)
include W

theorem twice_read (zero : rearShift A g z=0) (first : reverseStep A g b=reverseMark A g b)
    (cubic : signedThird A b g=0) :
    let T:=reverseStep A g (reverseStep A g b) k
    let Q:=reverseStep A g (reverseMark A g (reverseMark A g b)) k
    2*Q=rearShift A g k*T := by
  let M:=reverseStep A g
  let H:=reverseMark A g
  have h0 (w : I→K) : H w z=0 := by change rearShift A g z*w z=0;rw [zero,zero_mul]
  have vanish : M (M (H b)) k=0 := by
    rw [W.fourth,W.at0,W.left,W.right,h0]
    ring
  have e:=congrFun cubic k
  change 2*M (H (H b)) k - M (M (H b)) k - rearShift A g k*M (H b) k=0 at e
  change 2*M (H (H b)) k=rearShift A g k*M (M b) k
  rw [vanish] at e
  rw [show M b=H b from first]
  linear_combination e

theorem active_pivot [CharZero K] (zero : rearShift A g z=0)
    (lu : rearShift A g u≠0) (lv : rearShift A g v≠0) (dif : rearShift A g u≠rearShift A g v)
    (wu : b u≠0) (wv : b v≠0) (fed : q≠0 ∨ r≠0)
    (first : reverseStep A g b=reverseMark A g b) (cubic : signedThird A b g=0) :
    reverseStep A g (reverseStep A g b) k≠0 := by
  let f:=rearShift A g
  let M:=reverseStep A g
  let H:=reverseMark A g
  have z0 (w : I→K) : H w z=0:=by change f z*w z=0;rw [show f z=0 from zero,zero_mul]
  have e1 : M (M b) k=q*f u*b u+r*f v*b v := by
    rw [show M b=H b from first,W.fourth,z0]
    change p*0+q*(f u*b u)+r*(f v*b v)=_
    ring
  have e2 : M (H (H b)) k=q*(f u)^2*b u+r*(f v)^2*b v := by
    rw [W.fourth,z0]
    change p*0+q*(f u*(f u*b u))+r*(f v*(f v*b v))=_
    ring
  have pay : 2*(q*(f u)^2*b u+r*(f v)^2*b v)=f k*(q*f u*b u+r*f v*b v) := by
    rw [←e1,←e2]
    exact W.twice_read zero first cubic
  exact e1.trans_ne (separated_donor_sum lu lv dif wu wv fed pay (by norm_num))

end TwinWindow
end RKResearch.Certified.Graded.RearRead
