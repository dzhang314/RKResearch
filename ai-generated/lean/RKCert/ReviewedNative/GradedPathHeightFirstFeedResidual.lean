module

public import RKCert.ReviewedNative.GradedPathHeightSparseDonors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.GradedPathHeight.Profile
open scoped Matrix
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K] {H : ℕ}
variable {N : Matrix I I K} {b h d : I→K} (D : Profile N b H)

theorem first_feed_residual {j i : I} (head : D.Alone 1 j) (ai : D.active i) (li : D.level i=2)
    (g : K) (p : K) (ng : g≠0) (t0 : h j≠0) (cut : D.Col 1 h) (once : N *ᵥ 1=h)
    (val : ∀ k,d k=g^2+2*g*h k+2*(N *ᵥ h) k-(h k)^2)
    (cubic : ∀ k,g^2*h k*d k=p*(N *ᵥ d) k) (twice : h i=2*h j) :
    N i j*(4*h j*g^2-(g^2+2*g*h j-(h j)^2)*(2*g-h j))=
      2*g^2*h j*(3*h j-2*g) := by
  let v := d-g^2 • (1:I→K)
  have dh : D.Col 2 (N *ᵥ h):=by simpa only [pow_one] using D.col_power cut 1
  have cv : D.Col 1 v:=by
    intro k ak ck
    by_contra! lo
    have z : h k=0:=by by_contra nz;have := cut k ak nz;omega
    have y : (N *ᵥ h) k=0:=by by_contra nz;have := dh k ak nz;omega
    apply ck
    change d k-g^2*1=0
    rw [val,z,y]
    ring
  have dv : D.Col 2 (N *ᵥ v):=by simpa only [pow_one] using D.col_power cv 1
  have e0 : (N *ᵥ h) j=0:=by
    by_contra nz
    have lo:=dh j head.1 nz
    have hj:=head.2.1
    omega
  have e1 : (N *ᵥ v) j=0:=by
    by_contra nz
    have lo:=dv j head.1 nz
    have hj:=head.2.1
    omega
  have nd (k : I) : (N *ᵥ d) k=(N *ᵥ v) k+g^2*h k:=by
    dsimp only [v]
    rw [Matrix.mulVec_sub,Matrix.mulVec_smul,once]
    change (N *ᵥ d) k=((N *ᵥ d) k-g^2*h k)+g^2*h k
    ring
  have dj : d j=g^2+2*g*h j-(h j)^2:=by rw [val,e0];ring
  have initial:=cubic j
  rw [nd j,e1,zero_add] at initial
  have cal : p=d j:=by
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 ng) t0)
    linear_combination -initial
  have hh:=cubic i
  rw [cal,nd i,D.next_site_read head ai li cv,twice,dj,val i,
    D.next_site_read head ai li cut,twice] at hh
  change g^2*(2*h j)*(g^2+2*g*(2*h j)+2*(N i j*h j)-(2*h j)^2)=
    (g^2+2*g*h j-(h j)^2)*(N i j*(d j-g^2*1)+g^2*(2*h j)) at hh
  rw [dj] at hh
  apply mul_right_cancel₀ t0
  linear_combination hh

end RKResearch.Certified.GradedPathHeight.Profile
