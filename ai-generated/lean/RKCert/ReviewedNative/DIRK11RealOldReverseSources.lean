module

public import RKCert.ReviewedNative.DIRK11RealOrdinaryReads
public import RKCert.ReviewedNative.DIRK11OldGhostSurplus

@[expose] public section

/-! The actual three ordinary V targets and the first old-ghost
calibration, before the physical transpose/clock rescaling. -/
namespace RKResearch.Certified.Graded.DualMoment11.FourSample

open RealInterval.IntegerTrace Polynomial
open scoped Polynomial

noncomputable def nu (x : Contact.Inputs) :=
  ((polyOut6 x).eval x.r-(B x).eval x.r-
    (x.r^2-1)*(Csource x).eval x.r/(B x).eval x.r)/(Contact.barH x).eval x.r

noncomputable def Lambda (x : Contact.Inputs) := polyOut6 x-nu x • Contact.barH x

theorem Lambda_r (x : Contact.Inputs) (dom : Contact.Sweep.Domain x) :
    (Lambda x).eval x.r=(B x).eval x.r+(x.r^2-1)*(Csource x).eval x.r/(B x).eval x.r := by
  simp only [Lambda,eval_sub,eval_smul,smul_eq_mul,nu,div_mul_cancel₀ _ (Contact.Sweep.barH_positive dom).ne']
  ring

private theorem integral_X (P : ℝ[X]) :
    Jacobi.primitive (X*P)=X*Jacobi.primitive P-Jacobi.primitive (Jacobi.primitive P) := by
  let S := X*Jacobi.primitive P-Jacobi.primitive (Jacobi.primitive P)
  have d : derivative S=X*P := by
    simp [S,derivative_sub,derivative_mul,Jacobi.derivative_primitive]
  have z : S.eval 0=0 := by simp [S,Jacobi.primitive_at_zero]
  have h := Jacobi.derivative_sub_const S
  rwa [d,z,C_0,sub_zero] at h

/-- All three ordinary V right sides vanish exactly on the four
samples where the known mass is g=b Pg. The theorem is independent
of any solved reverse matrix. -/
theorem ordinary_V_zero (x : Contact.Inputs) (dom : Contact.Sweep.Domain x)
    (cond : (RootPrefix.PZA x.z x.a).eval x.p=0) (u w : ℝ)
    (sample : u=1 ∨ (S x).eval u=0) :
    let g := w*(polyIn0 x).eval u
    g*(B x).eval u-w*(Jacobi.primitive (P x)).eval u=0 ∧
    g*(u*(B x).eval u-(Csource x).eval u)-w*(Jacobi.primitive (X*P x)).eval u=0 ∧
    g*(Lambda x).eval u-w*(Jacobi.primitive (X^2*P x)).eval u+
      nu x*w*(hSource x).eval u=0 := by
  obtain ⟨bp,cp,_⟩ := ordinary_actual x dom cond u sample
  have mh : (modulus x).eval u=0 := by
    rw [modulus_at]
    rcases sample with h | h
    · rw [h,sub_self,zero_mul]
    · rw [h,mul_zero]
  obtain ⟨eh,_,em⟩ := bar_reads x dom u mh
  rw [moment_at] at em
  have hi : (Jacobi.primitive (X*P x)).eval u =
      u*(Jacobi.primitive (P x)).eval u-(Jacobi.primitive (Jacobi.primitive (P x))).eval u := by
    rw [integral_X,eval_sub,eval_mul,eval_X]
  let gp := (polyIn0 x).eval u
  change w*gp*(B x).eval u-w*(Jacobi.primitive (P x)).eval u=0 ∧
    w*gp*(u*(B x).eval u-(Csource x).eval u)-w*(Jacobi.primitive (X*P x)).eval u=0 ∧
    w*gp*(Lambda x).eval u-w*(Jacobi.primitive (X^2*P x)).eval u+nu x*w*(hSource x).eval u=0
  dsimp [gp]
  rw [hi,←bp,←cp,←em,←eh]
  simp only [Lambda,eval_sub,eval_smul,smul_eq_mul]
  constructor <;> [skip; constructor] <;> ring

private theorem ell_register (x : Contact.Inputs) :
    RootPrefix.v113 (asPrefix x)=OldOrdinary.ell x.p (s0 x) (s2 x) := by
  have e0 := b_at x 0
  have e1 := b_at x 1
  change Contact.v85 x=_
  simp only [B,eval_add,eval_C,eval_mul,eval_X,zero_mul,mul_zero,add_zero,
    one_mul,mul_one,OldOrdinary.b] at e0 e1
  linarith only [e0,e1]

private theorem mu_register (x : Contact.Inputs) :
    RootPrefix.v117 (asPrefix x)= -OldOrdinary.mu x.p (s0 x) (s2 x) := by
  have e := b_at x 0
  change Contact.v89 x=_
  simpa [B,OldOrdinary.b] using e

theorem C_prefix (x : Contact.Inputs) (u : ℝ) :
    RootPrefix.cEval (asPrefix x) u=(Csource x).eval u := by
  have d : RootPrefix.v137 (asPrefix x)=10*(2*x.p+3) := by
    simp only [RootPrefix.v137,RootPrefix.v136,RootPrefix.v135,RootPrefix.v134,
      RootPrefix.v91,RootPrefix.v88,RootPrefix.v2,asPrefix]
    norm_num
    ring
  simp only [RootPrefix.cEval,C_at,OldOrdinary.c,OldOrdinary.c0,OldOrdinary.c1,OldOrdinary.c2,
    RootPrefix.v139,RootPrefix.v140,RootPrefix.v141,RootPrefix.v138,RootPrefix.v133,RootPrefix.v132,
    RootPrefix.v131,RootPrefix.v130,RootPrefix.v129,RootPrefix.v128,RootPrefix.v127,RootPrefix.v126,
    RootPrefix.v125,RootPrefix.v124,RootPrefix.v123,RootPrefix.v122,RootPrefix.v121,RootPrefix.v120,
    RootPrefix.v99,RootPrefix.v82,RootPrefix.v32,ell_register,mu_register,d,RootPrefix.v2,asPrefix,
    div_eq_mul_inv]
  norm_num
  ring

theorem B_prefix (x : Contact.Inputs) (u : ℝ) : RootPrefix.bEval (asPrefix x) u=(B x).eval u := by
  rw [b_at]
  simp [RootPrefix.bEval,ell_register,mu_register,OldOrdinary.b,sub_eq_add_neg,add_comm]

theorem first_cubic_match (x : Contact.Inputs) (u : ℝ) :
    (RootPrefix.F (asPrefix x)).eval u=
      (Csource x).eval u*((B x).eval u+u-1)-(u-1)*((B x).eval u)^2 := by
  rw [RootPrefix.first_source,C_prefix,B_prefix]

private theorem lambdaLive (x : Contact.Inputs) (d : Contact.Sweep.Domain x) :
    OldOrdinary.lam x.p (s0 x) (s2 x)≠0 :=
  div_ne_zero (pow_ne_zero _ (livep x d)) (liveH x d)

private theorem B1_live_actual (x : Contact.Inputs) (d : Contact.Sweep.Domain x) : (B x).eval 1≠0 := by
  rw [b_at]
  exact liveB1 x d

/-- At the first ghost the real chart and actual Lambda calibration
pay both higher reads whenever the zeroth square solve is satisfied. -/
theorem first_V_surplus (x : Contact.Inputs) (d : Contact.Sweep.Domain x)
    (first : (RootPrefix.FZAP x.z x.a x.p).eval x.r=0)
    (α : ℝ) (square : α+kappa x*(Ksource x).eval x.r=(B x).eval x.r) :
    α*x.r+kappa x*(Ksource x).eval x.r=x.r*(B x).eval x.r-(Csource x).eval x.r ∧
    α*x.r^2+kappa x*(Ksource x).eval x.r=(Lambda x).eval x.r := by
  change (RootPrefix.F (asPrefix x)).eval x.r=0 at first
  rw [first_cubic_match] at first
  have r1 : x.r≠1 := by
    have h := (Contact.Sweep.b3.covers_iff _).1 d.r
    have upper : Contact.Sweep.b3.upperPoint<1 := by
      norm_num [Contact.Sweep.b3,Box.upperPoint,scale]
    exact (h.2.trans_lt upper).ne
  have hK : ((x.r-1)*(kappa x*(Ksource x).eval x.r)-(Csource x).eval x.r)*(B x).eval 1 =
      -((Csource x).eval x.r*((B x).eval x.r+x.r-1)-(x.r-1)*((B x).eval x.r)^2) := by
    have e := OldOrdinary.compact_old_marker x.p (s0 x) (s2 x) x.r (lambdaLive x d) (liveB1 x d)
    have k : kappa x=OldOrdinary.kappa x.p (s0 x) (s2 x) := by unfold kappa OldOrdinary.kappa OldOrdinary.lam; rw [b_at]; rfl
    simpa only [k,K_at,C_at,b_at,OldOrdinary.firstCubic,mul_assoc] using e
  exact OldGhost.first_surplus x.r α (kappa x*(Ksource x).eval x.r)
    ((B x).eval x.r) ((Csource x).eval x.r) ((B x).eval 1) ((Lambda x).eval x.r)
    r1 (liveBr x d) (B1_live_actual x d) first hK (Lambda_r x d) square

end RKResearch.Certified.Graded.DualMoment11.FourSample

#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.ordinary_V_zero
#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.first_V_surplus
