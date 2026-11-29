module

public import RKCert.ReviewedNative.DIRK11OrdinarySampleAlgebra
public import RKCert.ReviewedNative.DIRK11RealOrdinaryGuards
public import RKCert.ReviewedNative.DIRK11RealBarSourceIdentities

@[expose] public section

/-! Actual real ordinary sample values in the reverse coordinate.
These are the zero-read equations used by the sparse reverse V rows. -/
namespace RKResearch.Certified.Graded.DualMoment11.FourSample

open RealInterval.IntegerTrace Polynomial
open scoped Polynomial

abbrev asPrefix (x : Contact.Inputs) : RootPrefix.Inputs := ⟨x.z,x.a,x.p,x.r,0,0⟩
noncomputable abbrev s0 (x : Contact.Inputs) := Contact.v65 x
noncomputable abbrev s1 (x : Contact.Inputs) := Contact.v63 x
noncomputable abbrev s2 (x : Contact.Inputs) := Contact.v61 x

theorem livep (x : Contact.Inputs) (dom : Contact.Sweep.Domain x) : x.p≠0 :=
  Contact.OrdinaryGuards.parameter dom

theorem livep6 (x : Contact.Inputs) (dom : Contact.Sweep.Domain x) : x.p+6≠0 := by
  simpa [Contact.v74,Contact.v2,Contact.v66] using Contact.OrdinaryGuards.pPlusSix dom

theorem live2p3 (x : Contact.Inputs) (dom : Contact.Sweep.Domain x) : 2*x.p+3≠0 := by
  have e : Contact.v106 x=2*x.p+3 := by
    simp [Contact.v106,Contact.v105,Contact.v69,Contact.v67,Contact.v2]
    ring
  rw [←e]
  exact Contact.OrdinaryGuards.twoPPlusThree dom

theorem liveH (x : Contact.Inputs) (dom : Contact.Sweep.Domain x) :
    OldOrdinary.leading x.p (s0 x) (s2 x)≠0 := by
  change H x≠0
  rw [←h_eq]
  exact Contact.OrdinaryGuards.denomH dom

theorem b_at (x : Contact.Inputs) (u : ℝ) :
    (B x).eval u=OldOrdinary.b x.p (s0 x) (s2 x) u := by
  simp only [B,eval_add,eval_C,eval_mul,eval_X,OldOrdinary.b,OldOrdinary.ell,OldOrdinary.mu,
    OldOrdinary.lam,OldOrdinary.leading,Contact.v85,Contact.v83,Contact.v84,Contact.v82,Contact.v89,
    Contact.v88,Contact.v87,Contact.v86,Contact.v81,Contact.v80,Contact.v74,Contact.v70,
    Contact.v66,Contact.v2,h_eq,H,s0,s2,div_eq_mul_inv]
  norm_num
  ring

theorem liveB1 (x : Contact.Inputs) (dom : Contact.Sweep.Domain x) :
    OldOrdinary.b x.p (s0 x) (s2 x) 1≠0 := by
  rw [←b_at]
  have e : (B x).eval 1=Contact.v131 x := by simp [B,Contact.v131,add_comm]
  rw [e]
  exact Contact.OrdinaryGuards.BAtOne dom

theorem liveBr (x : Contact.Inputs) (dom : Contact.Sweep.Domain x) :
    (B x).eval x.r≠0 := by
  have e : (B x).eval x.r=Contact.v114 x := by
    simp [B,Contact.v114,Contact.v113,Contact.v3]
    ring
  rw [e]
  exact Contact.OrdinaryGuards.BAtR dom

theorem solved_s1 (x : Contact.Inputs) (dom : Contact.Sweep.Domain x)
    (cond : (RootPrefix.PZA x.z x.a).eval x.p=0) :
    s1 x=OldOrdinary.sone x.p (s0 x) (s2 x) := by
  have e := RootPrefix.conditional_source (asPrefix x) x.p
  change (RootPrefix.PZA x.z x.a).eval x.p =
    x.p^3+(s1 x-3*s2 x-s0 x)*x.p^2/2+(6*s1 x-9*s0 x)*x.p/2-9*s0 x at e
  rw [cond] at e
  exact OldOrdinary.solve_sone x.p (s0 x) (s1 x) (s2 x) (livep x dom) (livep6 x dom) e.symm

theorem s_at (x : Contact.Inputs) (u : ℝ) (h : s1 x=OldOrdinary.sone x.p (s0 x) (s2 x)) :
    (S x).eval u=OldOrdinary.ordinary x.p (s0 x) (s2 x) u := by
  unfold S OldOrdinary.ordinary
  rw [Contact.cubic_eval]
  change s0 x+s1 x*u+s2 x*u^2+1*u^3=_
  rw [h]
  ring

theorem P_at (x : Contact.Inputs) (u : ℝ) :
    (P x).eval u=OldOrdinary.numerator x.p u := by
  simp [P,OldOrdinary.numerator]
  ring

theorem Pg_at_old (x : Contact.Inputs) (u : ℝ) (h : s1 x=OldOrdinary.sone x.p (s0 x) (s2 x)) :
    (polyIn0 x).eval u=OldOrdinary.multiplier x.p (s0 x) (s2 x) u := by
  rw [pg_at,P_at,s_at x u h]
  unfold kappa OldOrdinary.multiplier OldOrdinary.kappa OldOrdinary.lam
  rw [b_at]
  rfl

noncomputable def Csource (x : Contact.Inputs) : ℝ[X] :=
  C (OldOrdinary.c0 x.p (s0 x) (s2 x)) +
  C (OldOrdinary.c1 x.p (s0 x) (s2 x))*X +
  C (OldOrdinary.c2 x.p (s0 x) (s2 x))*X^2

noncomputable def Ksource (x : Contact.Inputs) : ℝ[X] :=
  C (OldOrdinary.k0 x.p (s0 x) (s2 x)) +
  C (OldOrdinary.k1 x.p (s0 x) (s2 x))*X +
  C (OldOrdinary.k2 x.p (s0 x) (s2 x))*X^2

theorem C_at (x : Contact.Inputs) (u : ℝ) :
    (Csource x).eval u=OldOrdinary.c x.p (s0 x) (s2 x) u := by simp [Csource,OldOrdinary.c]

theorem K_at (x : Contact.Inputs) (u : ℝ) :
    (Ksource x).eval u=OldOrdinary.k x.p (s0 x) (s2 x) u := by simp [Ksource,OldOrdinary.k]

private theorem prim_term (a : ℝ) (i : ℕ) :
    Jacobi.primitive (C a*X^i)=C ((((i+1:ℕ):ℝ)⁻¹)*a)*X^(i+1) := by
  rw [C_mul_X_pow_eq_monomial,Jacobi.primitive_monomial,C_mul_X_pow_eq_monomial]

private theorem p_shape (x : Contact.Inputs) :
    P x=C (x.p^2/(x.p+6))*X^1+C x.p*X^2+C 1*X^3 := by
  unfold P
  simp only [C_1]
  ring

theorem firstP_at (x : Contact.Inputs) (u : ℝ) :
    (Jacobi.primitive (P x)).eval u=OldOrdinary.firstPrimitive x.p u := by
  rw [p_shape]
  simp only [map_add,prim_term,eval_add,eval_mul,eval_C,eval_X,eval_pow,OldOrdinary.firstPrimitive]
  norm_num
  ring

theorem secondP_at (x : Contact.Inputs) (u : ℝ) :
    (Jacobi.primitive (Jacobi.primitive (P x))).eval u=OldOrdinary.secondPrimitive x.p u := by
  rw [p_shape]
  simp only [map_add,prim_term,eval_add,eval_mul,eval_C,eval_X,eval_pow,OldOrdinary.secondPrimitive]
  norm_num
  ring

theorem rPrim_at (x : Contact.Inputs) (u : ℝ) (h : s1 x=OldOrdinary.sone x.p (s0 x) (s2 x)) :
    (Jacobi.primitive (R x)).eval u=OldOrdinary.oldPrimitive x.p (s0 x) (s2 x) u := by
  have e : R x=C (s0 x)*X^1+C (s1 x)*X^2+C (s2 x)*X^3+C 1*X^4 := by
    unfold R S Contact.cubic
    ring
  rw [e,h]
  simp only [map_add,prim_term,eval_add,eval_mul,eval_C,eval_X,eval_pow,OldOrdinary.oldPrimitive]
  norm_num
  ring

/-- Actual ordinary samples pay both short V sources and the K0
auxiliary source for the fourth zero diagonal. -/
theorem ordinary_actual (x : Contact.Inputs) (dom : Contact.Sweep.Domain x)
    (cond : (RootPrefix.PZA x.z x.a).eval x.p=0) (u : ℝ)
    (sample : u=1 ∨ (S x).eval u=0) :
    (B x).eval u*(polyIn0 x).eval u=(Jacobi.primitive (P x)).eval u ∧
    (Csource x).eval u*(polyIn0 x).eval u=(Jacobi.primitive (Jacobi.primitive (P x))).eval u ∧
    (Ksource x).eval u*(polyIn0 x).eval u=-(Jacobi.primitive (R x)).eval u := by
  have h := solved_s1 x dom cond
  rw [s_at x u h] at sample
  simp only [b_at,Pg_at_old x u h,C_at,K_at,firstP_at,secondP_at,rPrim_at x u h]
  exact OldOrdinary.ordinary_reads x.p (s0 x) (s2 x) u (livep x dom) (livep6 x dom)
    (live2p3 x dom) (liveH x dom) (liveB1 x dom) sample

end RKResearch.Certified.Graded.DualMoment11.FourSample

#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.ordinary_actual
