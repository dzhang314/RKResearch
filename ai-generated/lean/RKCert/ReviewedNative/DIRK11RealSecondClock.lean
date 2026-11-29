module

public import RKCert.ReviewedNative.DIRK11RealOldReverseSources

@[expose] public section

/-! The actual second clock is the other root of L2. This stage
rules out using an unrelated root of the final contact cubic. -/
namespace RKResearch.Certified.Graded.DualMoment11.FourSample

open RealInterval.IntegerTrace Polynomial
open scoped Polynomial

noncomputable def tzero (x : Contact.Inputs) := (x.r-1)/(B x).eval x.r

noncomputable def L2 (x : Contact.Inputs) :=
  (X-1)*B x-(1+tzero x) • Csource x

noncomputable def DL (x : Contact.Inputs) :=
  C (Contact.v124 x+Contact.v125 x*x.r)+C (Contact.v125 x)*X

private theorem v114_eq (x : Contact.Inputs) : Contact.v114 x=(B x).eval x.r := by
  simp [B,Contact.v114,Contact.v113,Contact.v3]
  ring

theorem v116_eq (x : Contact.Inputs) : Contact.v116 x=tzero x := by
  simp only [Contact.v116,Contact.v112,Contact.v115,Contact.v3,Contact.v31,
    tzero,v114_eq,div_eq_mul_inv]
  norm_num <;> ring <;> simp

private theorem Clinear (x : Contact.Inputs) : Contact.v110 x=OldOrdinary.c1 x.p (s0 x) (s2 x) := by
  have u := C_prefix x 1
  have v := C_prefix x (-1)
  change RootPrefix.v140 (asPrefix x)=_
  simp [RootPrefix.cEval,Csource] at u v
  linarith only [u,v]

private theorem Cquadratic (x : Contact.Inputs) : Contact.v111 x=OldOrdinary.c2 x.p (s0 x) (s2 x) := by
  have u := C_prefix x 1
  have v := C_prefix x (-1)
  have o := C_prefix x 0
  change RootPrefix.v141 (asPrefix x)=_
  simp [RootPrefix.cEval,Csource] at u v o
  linarith only [u,v,o]

private theorem L1_eq (x : Contact.Inputs) :
    Contact.v124 x=Contact.v89 x-Contact.v85 x-(1+tzero x)*OldOrdinary.c1 x.p (s0 x) (s2 x) := by
  simp only [Contact.v124,Contact.v119,Contact.v118,Contact.v122,Contact.v120,Contact.v117,
    Contact.v31,Contact.v15,Clinear,v116_eq]
  norm_num
  ring

private theorem L2_eq (x : Contact.Inputs) :
    Contact.v125 x=Contact.v85 x-(1+tzero x)*OldOrdinary.c2 x.p (s0 x) (s2 x) := by
  simp only [Contact.v125,Contact.v123,Contact.v121,Contact.v117,Contact.v31,Contact.v15,
    Cquadratic,v116_eq]
  norm_num
  ring

theorem L2_coeff (x : Contact.Inputs) (u : ℝ) :
    (L2 x).eval u=(-Contact.v89 x-(1+tzero x)*OldOrdinary.c0 x.p (s0 x) (s2 x))+
      Contact.v124 x*u+Contact.v125 x*u^2 := by
  simp only [L2,B,Csource,eval_mul,eval_sub,eval_X,eval_one,eval_smul,smul_eq_mul,eval_add,eval_C,
    eval_pow,L1_eq,L2_eq]
  ring

theorem L2_r (x : Contact.Inputs) (d : Contact.Sweep.Domain x)
    (first : (RootPrefix.FZAP x.z x.a x.p).eval x.r=0) : (L2 x).eval x.r=0 := by
  change (RootPrefix.F (asPrefix x)).eval x.r=0 at first
  rw [first_cubic_match] at first
  simp only [L2,eval_mul,eval_sub,eval_X,eval_one,eval_smul,smul_eq_mul,tzero]
  apply (mul_right_cancel₀ (liveBr x d) : _)
  field_simp [liveBr x d]
  linear_combination -first

theorem secondClock_trace (x : Contact.Inputs) :
    Contact.secondRootClock x= -Contact.v124 x/Contact.v125 x-x.r := by
  simp only [Contact.secondRootClock,Contact.v130,Contact.v128,Contact.v126,Contact.v127,Contact.v129,
    Contact.v3,div_eq_mul_inv]
  ring

theorem secondClock_DL (x : Contact.Inputs) (d : Contact.Sweep.Domain x) :
    (DL x).eval (Contact.secondRootClock x)=0 := by
  simp only [DL,eval_add,eval_mul,eval_C,eval_X,secondClock_trace]
  field_simp [Contact.OrdinaryGuards.secondLeading d]
  ring

theorem L2_deflate (x : Contact.Inputs) (d : Contact.Sweep.Domain x)
    (first : (RootPrefix.FZAP x.z x.a x.p).eval x.r=0) (u : ℝ) :
    (L2 x).eval u=(u-x.r)*(DL x).eval u := by
  have hr := L2_r x d first
  rw [L2_coeff] at hr ⊢
  simp only [DL,eval_add,eval_mul,eval_C,eval_X]
  linear_combination hr

theorem tzero_denom (x : Contact.Inputs) (d : Contact.Sweep.Domain x) :
    1-Contact.v85 x*tzero x=(B x).eval 1/(B x).eval x.r := by
  simp only [tzero,B,eval_add,eval_mul,eval_C,eval_X,eval_one,mul_one]
  have bnr : Contact.v89 x+Contact.v85 x*x.r≠0 := by
    simpa only [B,eval_add,eval_mul,eval_C,eval_X] using liveBr x d
  field_simp [bnr]
  ring

theorem r_mobius (x : Contact.Inputs) (d : Contact.Sweep.Domain x) :
    x.r=(1+Contact.v89 x*tzero x)/(1-Contact.v85 x*tzero x) := by
  have hy : 1-Contact.v85 x*tzero x≠0 := by
    rw [tzero_denom x d,b_at]
    exact div_ne_zero (liveB1 x d) (liveBr x d)
  apply (eq_div_iff hy).mpr
  have ex : (B x).eval x.r=Contact.v89 x+Contact.v85 x*x.r := by simp [B]
  have et : tzero x*(B x).eval x.r=x.r-1 := div_mul_cancel₀ _ (liveBr x d)
  rw [ex] at et
  linear_combination -et

theorem secondClock_root (x : Contact.Inputs) (d : Contact.Sweep.Domain x)
    (first : (RootPrefix.FZAP x.z x.a x.p).eval x.r=0) :
    (L2 x).eval (Contact.secondRootClock x)=0 := by
  rw [L2_deflate x d first,secondClock_DL x d,mul_zero]

end RKResearch.Certified.Graded.DualMoment11.FourSample

#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.secondClock_DL
#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.r_mobius
