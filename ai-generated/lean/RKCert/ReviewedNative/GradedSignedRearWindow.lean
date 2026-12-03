module

public import RKCert.ReviewedNative.GradedSignedPrefixPivots
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

@[expose] public section
/-! Literal transfer through one signed source, two neighbors, and one
further row. Skipped source and unequal donor taps are retained. -/
namespace RKResearch.Certified.Graded.RearRead
open Module
variable {I K : Type*} [Fintype I] [Field K]

/-- The four read maps are all full strict rows of the original transpose. -/
structure TwinWindow (M : (I→K)→ₗ[K](I→K)) (z u v k : I) (a c p q r : K) : Prop where
  at0 : ∀ w,M w z=0
  left : ∀ w,M w u=a*w z
  right : ∀ w,M w v=c*w z
  fourth : ∀ w,M w k=p*w z+q*w u+r*w v

def twinSites (z u v k : I) : Fin 4→I := ![z,u,v,k]

theorem TwinWindow.prefix {A : Matrix I I K} {g a c p q r : K} {z u v k : I}
    (W : TwinWindow (reverseStep A g) z u v k a c p q r) : ClosedPrefix A g (twinSites z u v k) := by
  intro i w h
  fin_cases i
  · exact W.at0 w
  · change reverseStep A g w u=0
    rw [W.left,show w z=0 from h 0 (by decide),mul_zero]
  · change reverseStep A g w v=0
    rw [W.right,show w z=0 from h 0 (by decide),mul_zero]
  · change reverseStep A g w k=0
    rw [W.fourth,show w z=0 from h 0 (by decide),show w u=0 from h 1 (by decide),
      show w v=0 from h 2 (by decide)]
    ring

theorem separated_donor_sum {x y bu bv a c h : K} (xx : x≠0) (yy : y≠0) (xy : x≠y)
    (liveU : bu≠0) (liveV : bv≠0) (edge : a≠0 ∨ c≠0)
    (eq : 2*(a*x^2*bu+c*y^2*bv)=h*(a*x*bu+c*y*bv)) (two : (2:K)≠0) :
    a*x*bu+c*y*bv≠0 := by
  intro zero
  have kz : a*x^2*bu+c*y^2*bv=0:=by
    apply (mul_eq_zero.mp (show (2:K)*(a*x^2*bu+c*y^2*bv)=0 by rw [eq,zero,mul_zero])).resolve_left two
  have ap : a*((x-y)*x*bu)=0:=by linear_combination kz-y*zero
  have az: a=0:=(mul_eq_zero.mp ap).resolve_right (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr xy) xx) liveU)
  rw [az,zero_mul,zero_mul,zero_add] at zero
  have cz : c=0:=(mul_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right liveV)).resolve_right yy
  exact edge.elim (fun e=>e az) (fun e=>e cz)

end RKResearch.Certified.Graded.RearRead
