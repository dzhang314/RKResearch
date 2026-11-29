module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

@[expose] public section

/-! Exact symbolic ordinary sample identities in the original
reverse abscissa. Only the one conditional cubic is used. -/
namespace RKResearch.Certified.Graded.DualMoment11.OldOrdinary

noncomputable def sone (p s0 s2 : ℝ) :=
  ((3*s2+s0)*p^2-2*p^3+9*s0*p+18*s0)/(p*(p+6))

theorem solve_sone (p s0 s1 s2 : ℝ) (n : p≠0) (d : p+6≠0)
    (h : p^3+(s1-3*s2-s0)*p^2/2+(6*s1-9*s0)*p/2-9*s0=0) :
    s1=sone p s0 s2 := by
  apply (eq_div_iff (mul_ne_zero n d)).2
  linear_combination 2*h

noncomputable def leading (p s0 s2 : ℝ) := 12*(p^2*(s2-p)-(p+6)*s0)
noncomputable def lam (p s0 s2 : ℝ) := p^3/leading p s0 s2
noncomputable def ell (p s0 s2 : ℝ) := 1/4-lam p s0 s2
noncomputable def mu (p s0 s2 : ℝ) := p*(p+6)*s0/leading p s0 s2
noncomputable def b (p s0 s2 u : ℝ) := ell p s0 s2*u-mu p s0 s2
noncomputable def kappa (p s0 s2 : ℝ) := lam p s0 s2/b p s0 s2 1

noncomputable def ordinary (p s0 s2 u : ℝ) := u^3+s2*u^2+sone p s0 s2*u+s0
noncomputable def numerator (p u : ℝ) := u^3+p*u^2+(p^2/(p+6))*u
noncomputable def firstPrimitive (p u : ℝ) := u^4/4+p*u^3/3+(p^2/(p+6))*u^2/2
noncomputable def secondPrimitive (p u : ℝ) := u^5/20+p*u^4/12+(p^2/(p+6))*u^3/6
noncomputable def oldPrimitive (p s0 s2 u : ℝ) :=
  u^5/5+s2*u^4/4+sone p s0 s2*u^3/3+s0*u^2/2
noncomputable def multiplier (p s0 s2 u : ℝ) :=
  numerator p u+kappa p s0 s2*ordinary p s0 s2 u

theorem first_difference (p s0 s2 u : ℝ) (n : p≠0) (d : p+6≠0)
    (h : leading p s0 s2≠0) :
    firstPrimitive p u-b p s0 s2 u*numerator p u =
      lam p s0 s2*u*ordinary p s0 s2 u := by
  unfold firstPrimitive b numerator ordinary sone ell mu lam
  field_simp [n,d,h]
  unfold leading
  ring

theorem first_sample (p s0 s2 u : ℝ) (n : p≠0) (d : p+6≠0)
    (h : leading p s0 s2≠0) (r : b p s0 s2 1≠0)
    (w : u=1 ∨ ordinary p s0 s2 u=0) :
    b p s0 s2 u*multiplier p s0 s2 u=firstPrimitive p u := by
  have k : kappa p s0 s2*b p s0 s2 1=lam p s0 s2 :=
    div_mul_cancel₀ _ r
  have e := first_difference p s0 s2 u n d h
  unfold multiplier
  rcases w with w | w
  · subst u
    rw [mul_add,show b p s0 s2 1*(kappa p s0 s2*ordinary p s0 s2 1)=
      (kappa p s0 s2*b p s0 s2 1)*ordinary p s0 s2 1 by ring,k]
    linarith only [e]
  · rw [w,mul_zero,add_zero]
    rw [w,mul_zero] at e
    exact (sub_eq_zero.mp e).symm

noncomputable def c0 (p s0 s2 : ℝ) := 2*p*mu p s0 s2/(10*(2*p+3))
noncomputable def c1 (p s0 s2 : ℝ) :=
  (-(8*p+6)*mu p s0 s2-2*p*ell p s0 s2+p)/(10*(2*p+3))
noncomputable def c2 (p s0 s2 : ℝ) :=
  ((8*p+6)*ell p s0 s2-p)/(10*(2*p+3))
noncomputable def c (p s0 s2 u : ℝ) :=
  c0 p s0 s2+c1 p s0 s2*u+c2 p s0 s2*u^2

noncomputable def k0 (p s0 s2 : ℝ) :=
  ((mu p s0 s2)^2-(1+ell p s0 s2)*c0 p s0 s2)/lam p s0 s2
noncomputable def k1 (p s0 s2 : ℝ) :=
  (-2*ell p s0 s2*mu p s0 s2-(1+ell p s0 s2)*c1 p s0 s2)/lam p s0 s2
noncomputable def k2 (p s0 s2 : ℝ) :=
  ((ell p s0 s2)^2-(1+ell p s0 s2)*c2 p s0 s2)/lam p s0 s2
noncomputable def k (p s0 s2 u : ℝ) := k0 p s0 s2+k1 p s0 s2*u+k2 p s0 s2*u^2

noncomputable def sourceDen (p s0 s2 : ℝ) :=
  leading p s0 s2/4-p^3-p*(p+6)*s0

theorem B1_div (p s0 s2 : ℝ) (h : leading p s0 s2≠0) :
    b p s0 s2 1=sourceDen p s0 s2/leading p s0 s2 := by
  unfold b ell mu lam sourceDen
  field_simp [h]

theorem sourceDen_live (p s0 s2 : ℝ) (h : leading p s0 s2≠0)
    (r : b p s0 s2 1≠0) : sourceDen p s0 s2≠0 := by
  intro e
  rw [B1_div p s0 s2 h,e,zero_div] at r
  exact r rfl

theorem kappa_div (p s0 s2 : ℝ) (h : leading p s0 s2≠0) (r : b p s0 s2 1≠0) :
    kappa p s0 s2=p^3/sourceDen p s0 s2 := by
  unfold kappa lam
  rw [B1_div p s0 s2 h]
  field_simp [h,sourceDen_live p s0 s2 h r]

noncomputable def cq1 (p s0 s2 : ℝ) := c2 p s0 s2*(1+kappa p s0 s2)-1/20
noncomputable def cq0 (p s0 s2 : ℝ) :=
  c1 p s0 s2*(1+kappa p s0 s2)+c2 p s0 s2*(p+kappa p s0 s2*s2)-
    p/12-cq1 p s0 s2*(s2-1)

theorem second_difference (p s0 s2 u : ℝ) (n : p≠0) (d : p+6≠0) (e : 2*p+3≠0)
    (h : leading p s0 s2≠0) (r : b p s0 s2 1≠0) :
    c p s0 s2 u*multiplier p s0 s2 u-secondPrimitive p u =
      (u-1)*ordinary p s0 s2 u*(cq0 p s0 s2+cq1 p s0 s2*u) := by
  unfold c cq0 cq1 c0 c1 c2 multiplier numerator secondPrimitive ordinary sone
  rw [kappa_div p s0 s2 h r]
  unfold ell mu lam
  field_simp [n,d,e,h,sourceDen_live p s0 s2 h r]
  unfold sourceDen leading
  ring

/-- Integration of IP-BP=lambda R. Differentiating this equality
recovers exactly the first source difference, and all constants
vanish at zero. The coefficient proof is correspondingly small. -/
theorem integrated_difference (p s0 s2 u : ℝ) (n : p≠0) (d : p+6≠0)
    (h : leading p s0 s2≠0) :
    b p s0 s2 u*firstPrimitive p u-(1+ell p s0 s2)*secondPrimitive p u+
      lam p s0 s2*oldPrimitive p s0 s2 u=0 := by
  unfold firstPrimitive secondPrimitive oldPrimitive b ell mu lam sone
  field_simp [n,d,h]
  unfold leading
  ring

theorem lambda_k (p s0 s2 u : ℝ) (nl : lam p s0 s2≠0) :
    lam p s0 s2*k p s0 s2 u=(b p s0 s2 u)^2-(1+ell p s0 s2)*c p s0 s2 u := by
  unfold k k0 k1 k2 b c
  field_simp [nl]
  ring

/-- Exact first/second ordinary V reads and the fourth-diagonal
auxiliary row, from the one conditional cubic. -/
theorem ordinary_reads (p s0 s2 u : ℝ) (n : p≠0) (d : p+6≠0) (e : 2*p+3≠0)
    (h : leading p s0 s2≠0) (b1 : b p s0 s2 1≠0)
    (w : u=1 ∨ ordinary p s0 s2 u=0) :
    b p s0 s2 u*multiplier p s0 s2 u=firstPrimitive p u ∧
    c p s0 s2 u*multiplier p s0 s2 u=secondPrimitive p u ∧
    k p s0 s2 u*multiplier p s0 s2 u=-(oldPrimitive p s0 s2 u) := by
  have s0' : (u-1)*ordinary p s0 s2 u=0 := by
    rcases w with e | e
    · subst u; rw [sub_self,zero_mul]
    · rw [e,mul_zero]
  have c' := second_difference p s0 s2 u n d e h b1
  rw [s0',zero_mul] at c'
  have cp : c p s0 s2 u*multiplier p s0 s2 u=secondPrimitive p u := sub_eq_zero.mp c'
  have bp := first_sample p s0 s2 u n d h b1 w
  have nl : lam p s0 s2≠0 := div_ne_zero (pow_ne_zero _ n) h
  refine ⟨bp,cp,?_⟩
  apply (mul_left_cancel₀ nl : _)
  rw [mul_neg]
  apply eq_neg_of_add_eq_zero_left
  calc
    _ = (lam p s0 s2*k p s0 s2 u)*multiplier p s0 s2 u+
        lam p s0 s2*oldPrimitive p s0 s2 u := by ring
    _ = b p s0 s2 u*(b p s0 s2 u*multiplier p s0 s2 u)-
        (1+ell p s0 s2)*(c p s0 s2 u*multiplier p s0 s2 u)+
        lam p s0 s2*oldPrimitive p s0 s2 u := by rw [lambda_k p s0 s2 u nl]; ring
    _ = _ := by rw [bp,cp,integrated_difference p s0 s2 u n d h]

noncomputable def firstCubic (p s0 s2 u : ℝ) :=
  c p s0 s2 u*(b p s0 s2 u+u-1)-(u-1)*(b p s0 s2 u)^2

theorem compact_old_marker (p s0 s2 u : ℝ)
    (nl : lam p s0 s2≠0) (nb : b p s0 s2 1≠0) :
    ((u-1)*kappa p s0 s2*k p s0 s2 u-c p s0 s2 u)*b p s0 s2 1 =
      -firstCubic p s0 s2 u := by
  have hk := lambda_k p s0 s2 u nl
  have kb : kappa p s0 s2*b p s0 s2 1=lam p s0 s2 := div_mul_cancel₀ _ nb
  calc
    _ = (u-1)*(kappa p s0 s2*b p s0 s2 1)*k p s0 s2 u-c p s0 s2 u*b p s0 s2 1 := by ring
    _ = _ := by rw [kb,mul_assoc,hk]; unfold firstCubic b; ring

end RKResearch.Certified.Graded.DualMoment11.OldOrdinary

#print axioms RKResearch.Certified.Graded.DualMoment11.OldOrdinary.first_sample
#print axioms RKResearch.Certified.Graded.DualMoment11.OldOrdinary.compact_old_marker

#print axioms RKResearch.Certified.Graded.DualMoment11.OldOrdinary.ordinary_reads
