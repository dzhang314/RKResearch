module

public import RKCert.ReviewedNative.GradedForwardQuarticPivots
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.FrontRead
open RearRead CubicReads
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
variable {A : Matrix I I K} {g a c p q r : K} {z u v k : I}

/-- A true two-donor cubic cannot have a zero height-two feed.  The
fourth-head shift itself is not divided by and may vanish. -/
theorem twin_reads (W : TwinWindow (hop A g) z u v k a c p q r)
    (h0 : shift A g z=0) (hu : shift A g u≠0) (hv : shift A g v≠0)
    (dif : shift A g u≠shift A g v) (feed : q≠0 ∨ r≠0) (two : (2:K)≠0)
    (cubic : (2:K) • hop A g ((shift A g)^2)=hop A g (hop A g (shift A g))+
      mark A g (hop A g (shift A g))) :
    let h:=shift A g
    let M:=hop A g
    M h k≠0 ∧ 2*M (h^2) k=h k*M h k := by
  let h:=shift A g
  let M:=hop A g
  have z0 : h z=0:=h0
  have m2 : M (M h) k=0:=by
    rw [W.fourth,W.at0,W.left,W.right,z0]
    ring
  have e:=congrFun cubic k
  change 2*M (h^2) k=M (M h) k+h k*M h k at e
  rw [m2,zero_add] at e
  have h1 : M h k=q*h u+r*h v:=by rw [W.fourth,z0, mul_zero,zero_add]
  have h2 : M (h^2) k=q*(h u)^2+r*(h v)^2:=by
    rw [W.fourth]
    simp only [Pi.pow_apply,z0,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_add]
  refine ⟨h1.trans_ne ?_,e⟩
  have pay:=e
  rw [h1,h2] at pay
  have live : q*h u*1+r*h v*1≠0:=separated_donor_sum hu hv dif one_ne_zero one_ne_zero
    feed (by simpa only [mul_one] using pay) two
  simpa only [mul_one] using live

end RKResearch.Certified.Graded.FrontRead
