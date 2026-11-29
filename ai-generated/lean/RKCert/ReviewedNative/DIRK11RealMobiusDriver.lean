module

public import RKCert.ReviewedNative.DIRK11RealSecondClock

@[expose] public section

/-! Exact first cubic in Mobius coordinates on the real contact.
This is a local polynomial identity, not a generic-field pullback. -/
namespace RKResearch.Certified.Graded.DualMoment11.FourSample

open RealInterval.IntegerTrace Polynomial
open scoped Polynomial

noncomputable def mobiusDriver (p l m t : ℝ) :=
  6*(p+1)+(5*p+6)*t-p*t*t+2*t*(p*(t-9)-15)*l+t*(t-4)*(p*(t-3)-6)*m

noncomputable def cReal (p l m u : ℝ) :=
  (((8*p+6)*u-2*p)*(l*u-m)-p*u*(u-1))/(10*(2*p+3))

theorem quadratic_driver_factor (p l m t r : ℝ) (q : 2*p+3≠0) (y : 1-l*t≠0)
    (mob : r=(1-m*t)/(1-l*t)) :
    (r-1)*(l*r-m)-(1+t)*cReal p l m r =
      -(l-m)*mobiusDriver p l m t/(10*(2*p+3)*(1-l*t)^2) := by
  let A := 10*(2*p+3)
  let U := 1-m*t
  let V := 1-l*t
  have a0 : A≠0 := mul_ne_zero (by norm_num) q
  have v0 : V≠0 := y
  have rr : r*V=U := (eq_div_iff y).1 mob
  have v1 : (r-1)*V=U-V := by linarith only [rr]
  have v2 : (l*r-m)*V=l*U-m*V := by
    calc
      _ = l*(r*V)-m*V := by ring
      _ = _ := by rw [rr]
  have v3 : ((8*p+6)*r-2*p)*V=(8*p+6)*U-2*p*V := by
    calc
      _ = (8*p+6)*(r*V)-2*p*V := by ring
      _ = _ := by rw [rr]
  have lc : cReal p l m r*A=(((8*p+6)*r-2*p)*(l*r-m)-p*r*(r-1)) :=
    div_mul_cancel₀ _ a0
  apply (eq_div_iff (mul_ne_zero a0 (pow_ne_zero _ v0))).2
  change ((r-1)*(l*r-m)-(1+t)*cReal p l m r)*(A*V^2)=_
  calc
    _ = A*((r-1)*V)*((l*r-m)*V)-(1+t)*(cReal p l m r*A)*V^2 := by ring
    _ = A*((r-1)*V)*((l*r-m)*V)-
          (1+t)*((((8*p+6)*r-2*p)*V)*((l*r-m)*V)-p*(r*V)*((r-1)*V)) := by rw [lc]; ring
    _ = -(l-m)*mobiusDriver p l m t := by
      rw [v1,v2,v3,rr]
      unfold mobiusDriver
      dsimp [A,U,V]
      ring

private theorem ell_evaluation (x : Contact.Inputs) :
    Contact.v85 x=OldOrdinary.ell x.p (s0 x) (s2 x) := by
  have e0 := b_at x 0
  have e1 := b_at x 1
  simp [B,OldOrdinary.b] at e0 e1
  linarith only [e0,e1]

private theorem mu_evaluation (x : Contact.Inputs) :
    -Contact.v89 x=OldOrdinary.mu x.p (s0 x) (s2 x) := by
  have e := b_at x 0
  simp [B,OldOrdinary.b] at e
  linarith only [e]

theorem c_real_source (x : Contact.Inputs) (u : ℝ) :
    (Csource x).eval u=cReal x.p (Contact.v85 x) (-Contact.v89 x) u := by
  rw [C_at]
  simp only [cReal,ell_evaluation,mu_evaluation,OldOrdinary.c,OldOrdinary.c0,
    OldOrdinary.c1,OldOrdinary.c2,div_eq_mul_inv]
  ring

/-- The first driver is exact and all its field denominators are live
on the actual real chart. In particular we did not divide by the
coefficient of mu in the affine driver. -/
theorem literal_driver (x : Contact.Inputs) (d : Contact.Sweep.Domain x)
    (first : (RootPrefix.FZAP x.z x.a x.p).eval x.r=0) :
    mobiusDriver x.p (Contact.v85 x) (-Contact.v89 x) (tzero x)=0 := by
  have y : 1-Contact.v85 x*tzero x≠0 := by
    rw [tzero_denom x d,b_at]
    exact div_ne_zero (liveB1 x d) (liveBr x d)
  have b1 : Contact.v85 x-(-Contact.v89 x)≠0 := by
    have f : Contact.v85 x-(-Contact.v89 x)=(B x).eval 1 := by simp [B]; ring
    rw [f,b_at]
    exact liveB1 x d
  have g := quadratic_driver_factor x.p (Contact.v85 x) (-Contact.v89 x)
    (tzero x) x.r (live2p3 x d) y (by simpa only [neg_mul,sub_neg_eq_add] using r_mobius x d)
  have z := L2_r x d first
  simp only [L2,eval_sub,eval_mul,eval_X,eval_one,eval_smul,smul_eq_mul,c_real_source,
    B,eval_C,eval_add] at z
  rw [show Contact.v85 x*x.r-(-Contact.v89 x)=Contact.v89 x+Contact.v85 x*x.r by ring,z] at g
  have num := (div_eq_zero_iff.mp g.symm)
  rcases num with h | h
  · exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr b1)
  · exact (mul_ne_zero (mul_ne_zero (by norm_num) (live2p3 x d)) (pow_ne_zero _ y) h).elim

end RKResearch.Certified.Graded.DualMoment11.FourSample

#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.literal_driver
