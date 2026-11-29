module

public import RKCert.ReviewedNative.DIRK11RealMobiusDriver

@[expose] public section

/-! Named primitive-product bridge for the actual real second marker.
The ordinary square certificate may be imported independently. -/
namespace RKResearch.Certified.Graded.DualMoment11.FourSample

open RealInterval.IntegerTrace Polynomial
open scoped Polynomial

local notation "I" => Jacobi.primitive

private theorem anchoring {Q F : ℝ[X]} (d : derivative Q=F) (o : Q.eval 0=0) : I F=Q := by
  have h := Jacobi.derivative_sub_const Q
  rwa [d,o,C_0,sub_zero] at h

private theorem square_primitive (P : ℝ[X]) :
    I (X^2*P)=X^2*I P - C 2*X*I (I P)+C 2*I (I (I P)) := by
  apply anchoring
  · simp only [derivative_add,derivative_sub,derivative_mul,derivative_pow,derivative_X,
      derivative_C,Jacobi.derivative_primitive,zero_mul,zero_add,mul_one,Nat.reduceSub,
      pow_one,Nat.cast_ofNat]
    norm_num
    ring
  · simp [Jacobi.primitive_at_zero]

private theorem delta_parts (R : ℝ[X]) : I R - I (X*R)=(1-X)*I R+I (I R) := by
  have q : I (X*R)=X*I R - I (I R) := by
    apply anchoring
    · simp [derivative_sub,derivative_mul,Jacobi.derivative_primitive]
    · simp [Jacobi.primitive_at_zero]
  rw [q]
  ring

noncomputable def bSlope (x : Contact.Inputs) := OldOrdinary.ell x.p (s0 x) (s2 x)
noncomputable def oldLambda (x : Contact.Inputs) := OldOrdinary.lam x.p (s0 x) (s2 x)

private theorem Bder (x : Contact.Inputs) : derivative (B x)=C (bSlope x) := by
  have e0 := b_at x 0
  have e1 := b_at x 1
  simp [B,OldOrdinary.b] at e0 e1
  have sl : Contact.v85 x=bSlope x := by unfold bSlope; linarith only [e0,e1]
  simp [B,derivative_mul,sl]

private theorem integrated_two (x : Contact.Inputs) (d : Contact.Sweep.Domain x)
    (pRoot : (RootPrefix.PZA x.z x.a).eval x.p=0) :
    C (oldLambda x)*I (R x)=C (1+bSlope x)*I (I (P x))-B x*I (P x) := by
  apply Polynomial.funext
  intro u
  have h := solved_s1 x d pRoot
  have e := OldOrdinary.integrated_difference x.p (s0 x) (s2 x) u (livep x d) (livep6 x d) (liveH x d)
  simp only [eval_mul,eval_sub,eval_C,b_at,firstP_at,secondP_at,rPrim_at x u h,oldLambda,bSlope]
  linarith only [e]

private theorem integrated_three (x : Contact.Inputs) (d : Contact.Sweep.Domain x)
    (pRoot : (RootPrefix.PZA x.z x.a).eval x.p=0) :
    C (oldLambda x)*I (I (R x))=C (1+2*bSlope x)*I (I (I (P x)))-B x*I (I (P x)) := by
  let Q := C (oldLambda x)*I (I (R x))
  let E := C (1+2*bSlope x)*I (I (I (P x)))-B x*I (I (P x))
  have qd : derivative Q=C (oldLambda x)*I (R x) := by
    simp [Q,derivative_mul,Jacobi.derivative_primitive]
  have ed : derivative E=C (oldLambda x)*I (R x) := by
    simp only [E,derivative_sub,derivative_mul,derivative_C,zero_mul,zero_add,
      Jacobi.derivative_primitive,Bder]
    rw [integrated_two x d pRoot]
    simp only [map_add,map_mul,map_one,C_ofNat]
    ring
  have q0 : Q.eval 0=0 := by simp [Q,Jacobi.primitive_at_zero]
  have e0 : E.eval 0=0 := by simp [E,Jacobi.primitive_at_zero]
  exact (anchoring qd q0).symm.trans (anchoring ed e0)

noncomputable def Hmark (x : Contact.Inputs) :=
  X^2*B x-(X+C x.r)*Csource x+C ((x.r-1)*kappa x)*(X-1)*Ksource x-Lambda x

noncomputable def Wsource (x : Contact.Inputs) :=
  (X-1)*I (I (P x))-C (2+tzero x)*I (I (I (P x)))

/-- Actual primitive product for the second missing ghost read.
Every denominator is either part of the verified source solve or
an already live first-clock guard. -/
theorem hmark_product (x : Contact.Inputs) (dom : Contact.Sweep.Domain x)
    (cond : (RootPrefix.PZA x.z x.a).eval x.p=0)
    (u : ℝ) (sp : u=1 ∨ (S x).eval u=0) :
    (B x).eval 1*(Hmark x).eval u*(polyIn0 x).eval u =
      (B x).eval x.r*(Wsource x).eval u-(1-x.r)*oldLambda x*(deltaSource x).eval u+
        (B x).eval 1*nu x*(hSource x).eval u := by
  have m : (modulus x).eval u=0 := by
    rw [modulus_at]
    rcases sp with h | h
    · rw [h,sub_self,zero_mul]
    · rw [h,mul_zero]
  obtain ⟨bp,cp,kp⟩ := ordinary_actual x dom cond u sp
  obtain ⟨hb,_,hm⟩ := bar_reads x dom u m
  have hp : (Lambda x).eval u*(polyIn0 x).eval u=
      (I (X^2*P x)).eval u-nu x*(hSource x).eval u := by
    rw [←moment_at,←hm,←hb]
    simp only [Lambda,eval_sub,eval_smul,smul_eq_mul]
    ring
  have h1 : (B x).eval 1≠0 := by rw [b_at]; exact liveB1 x dom
  have bk : (B x).eval 1*kappa x=oldLambda x := by
    unfold kappa oldLambda OldOrdinary.lam
    rw [mul_comm,div_mul_cancel₀ _ h1]
    rfl
  have tr : (B x).eval x.r*tzero x=x.r-1 := by
    unfold tzero
    rw [mul_comm,div_mul_cancel₀ _ (liveBr x dom)]
  have d2 : oldLambda x*(I (I (R x))).eval u =
      (1+2*bSlope x)*(I (I (I (P x)))).eval u-(B x).eval u*(I (I (P x))).eval u := by
    have e := congrArg (Polynomial.eval u) (integrated_three x dom cond)
    simpa only [eval_mul,eval_C,eval_sub] using e
  have d3 : (deltaSource x).eval u=(1-u)*(I (R x)).eval u+(I (I (R x))).eval u := by
    rw [delta_eq,delta_parts,eval_add,eval_mul,eval_sub,eval_one,eval_X]
  have m2 : (I (X^2*P x)).eval u=u^2*(I (P x)).eval u-
      2*u*(I (I (P x))).eval u+2*(I (I (I (P x)))).eval u := by
    rw [square_primitive]
    simp
  have d4 : (u-1)*oldLambda x*(I (R x)).eval u=oldLambda x*(I (I (R x))).eval u-
      oldLambda x*(deltaSource x).eval u := by rw [d3]; ring
  have bx (v : ℝ) : (B x).eval v=bSlope x*v-OldOrdinary.mu x.p (s0 x) (s2 x) := b_at x v
  calc
    _ = (B x).eval 1*(u^2*((B x).eval u*(polyIn0 x).eval u)-
          (u+x.r)*((Csource x).eval u*(polyIn0 x).eval u)-
          (Lambda x).eval u*(polyIn0 x).eval u) +
          (x.r-1)*(u-1)*((B x).eval 1*kappa x)*((Ksource x).eval u*(polyIn0 x).eval u) := by
      simp only [Hmark,eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C,eval_one]
      ring
    _ = (B x).eval 1*((u-x.r)*(I (I (P x))).eval u-2*(I (I (I (P x)))).eval u+
            nu x*(hSource x).eval u)+(1-x.r)*((u-1)*oldLambda x*(I (R x)).eval u) := by
      rw [bp,cp,kp,hp,bk,m2]
      ring
    _ = _ := by
      simp only [Wsource,eval_sub,eval_mul,eval_C,eval_one,eval_X]
      rw [d4,d2,show (B x).eval x.r*((u-1)*(I (I (P x))).eval u-
            (2+tzero x)*(I (I (I (P x)))).eval u)=
        (B x).eval x.r*(u-1)*(I (I (P x))).eval u-
        (2*(B x).eval x.r+(B x).eval x.r*tzero x)*(I (I (I (P x)))).eval u by ring,tr]
      rw [bx 1,bx u,bx x.r]
      ring

/-- The primitive source read needed by the compact squared diagonal.
The third integral is the only term not already provided by B and C. -/
theorem square_primitive_reads (x : Contact.Inputs) (dom : Contact.Sweep.Domain x)
    (cond : (RootPrefix.PZA x.z x.a).eval x.p=0)
    (u : ℝ) (sp : u=1 ∨ (S x).eval u=0) :
    let G := (polyIn0 x).eval u
    let b := (B x).eval u
    let c := (Csource x).eval u
    let j := (I (I (I (P x)))).eval u
    oldLambda x*(deltaSource x).eval u =
      G*((u-1)*(b^2-(1+bSlope x)*c)-b*c)+(1+2*bSlope x)*j ∧
    (Wsource x).eval u=G*(u-1)*c-(2+tzero x)*j := by
  obtain ⟨bp,cp,_⟩ := ordinary_actual x dom cond u sp
  have ir := congrArg (Polynomial.eval u) (integrated_two x dom cond)
  have ir3 := congrArg (Polynomial.eval u) (integrated_three x dom cond)
  simp only [eval_mul,eval_C,eval_sub] at ir ir3
  dsimp only
  constructor
  · rw [delta_eq,delta_parts,eval_add,eval_mul,eval_sub,eval_one,eval_X]
    calc
      _ = (1-u)*(oldLambda x*(I (R x)).eval u)+oldLambda x*(I (I (R x))).eval u := by ring
      _ = _ := by rw [ir,ir3,←cp,←bp]; ring
  · simp only [Wsource,eval_sub,eval_mul,eval_C,eval_one,eval_X,←cp]
    ring

end RKResearch.Certified.Graded.DualMoment11.FourSample

#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.hmark_product
