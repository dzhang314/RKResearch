module

public import RKCert.ReviewedNative.DIRK11SecondSquareCompact
public import RKCert.ReviewedNative.DIRK11RealSecondMarkFromSquare
public import RKCert.ReviewedNative.DIRK11RealSecondWedgeGuard

@[expose] public section

/-! The real ordinary-square identity at the actual three ordinary
S-roots and at the distinct physical site 1. No order condition or
identity from the generic symbolic residue field is assumed. -/
namespace RKResearch.Certified.Graded.DualMoment11.FourSample

open RealInterval.IntegerTrace Polynomial
open scoped Polynomial

local notation "I" => Jacobi.primitive
local notation "ℓ" => Contact.v85
local notation "μ" => fun x => -Contact.v89 x
local notation "T" => tzero
local notation "Qsq" => CompactSquare.Q
local notation "Ysq" => CompactSquare.Y
local notation "Asq" => CompactSquare.A
local notation "Dsq" => CompactSquare.D
local notation "Usq" => CompactSquare.U
local notation "Osq" => CompactSquare.Omega

private theorem b_lit (x : Contact.Inputs) (u : ℝ) :
    (B x).eval u=ℓ x*u-μ x := by simp [B]; ring

private theorem slope_lit (x : Contact.Inputs) : bSlope x=ℓ x := by
  have e0 := b_at x 0
  have e1 := b_at x 1
  rw [b_lit] at e0 e1
  simp only [OldOrdinary.b,mul_one] at e0 e1
  unfold bSlope
  linarith only [e0,e1]

private theorem lambda_lit (x : Contact.Inputs) : oldLambda x=1/4-ℓ x := by
  rw [←slope_lit]
  simp only [bSlope,OldOrdinary.ell,oldLambda]
  ring

private theorem q_lit (x : Contact.Inputs) (dom : Contact.Sweep.Domain x) : Qsq x.p≠0 :=
  mul_ne_zero (by norm_num) (live2p3 x dom)

private theorem y_lit (x : Contact.Inputs) (dom : Contact.Sweep.Domain x) : Ysq (ℓ x) (T x)≠0 := by
  rw [CompactSquare.Y,tzero_denom x dom,b_at x 1]
  exact div_ne_zero (liveB1 x dom) (liveBr x dom)

private theorem rr_lit (x : Contact.Inputs) (dom : Contact.Sweep.Domain x) :
    x.r*Ysq (ℓ x) (T x)=CompactSquare.R (μ x) (T x) := by
  apply (eq_div_iff (y_lit x dom)).1
  simpa only [CompactSquare.Y,CompactSquare.R,neg_mul,sub_neg_eq_add] using r_mobius x dom

private theorem c_clear (x : Contact.Inputs) (dom : Contact.Sweep.Domain x) (u : ℝ) :
    Qsq x.p*(Csource x).eval u=CompactSquare.cnum x.p (ℓ x) (μ x) u := by
  rw [mul_comm,c_real_source]
  exact div_mul_cancel₀ _ (q_lit x dom)

private theorem l2_clear (x : Contact.Inputs) (dom : Contact.Sweep.Domain x) :
    Qsq x.p*Contact.v124 x=CompactSquare.E x.p (ℓ x) (μ x) (T x) ∧
    Qsq x.p*Contact.v125 x=Asq x.p (ℓ x) (T x) := by
  let q := Qsq x.p
  let t := T x
  let l := ℓ x
  let m := μ x
  let a := Asq x.p l t
  let e := CompactSquare.E x.p l m t
  have c (u : ℝ) : q*(L2 x).eval u=q*m-(1+t)*(2*x.p*m)+e*u+a*u^2 := by
    simp only [L2,eval_sub,eval_mul,eval_X,eval_one,eval_smul,smul_eq_mul]
    calc
      _ = q*(u-1)*(B x).eval u-(1+t)*(q*(Csource x).eval u) := by dsimp only [t]; ring
      _ = _ := by
        rw [b_lit,c_clear x dom]
        dsimp only [a,e,CompactSquare.A,CompactSquare.E,CompactSquare.cnum,t,l,m,q]
        ring
  have p (u : ℝ) : q*(L2 x).eval u=q*(-Contact.v89 x-(1+t)*OldOrdinary.c0 x.p (s0 x) (s2 x))+
      (q*Contact.v124 x)*u+(q*Contact.v125 x)*u^2 := by rw [L2_coeff]; dsimp only [t]; ring
  have h0 := (p 0).symm.trans (c 0)
  have h1 := (p 1).symm.trans (c 1)
  have hn := (p (-1)).symm.trans (c (-1))
  change q*Contact.v124 x=e ∧ q*Contact.v125 x=a
  constructor <;> linarith only [h0,h1,hn]

private theorem dl_clear (x : Contact.Inputs) (dom : Contact.Sweep.Domain x) (u : ℝ) :
    (Qsq x.p*Ysq (ℓ x) (T x))*(DL x).eval u =
      CompactSquare.E x.p (ℓ x) (μ x) (T x)*Ysq (ℓ x) (T x)+
      Asq x.p (ℓ x) (T x)*(CompactSquare.R (μ x) (T x)+u*Ysq (ℓ x) (T x)) := by
  simp only [DL,eval_add,eval_mul,eval_C,eval_X]
  obtain ⟨e,a⟩ := l2_clear x dom
  calc
    _ = (Qsq x.p*Contact.v124 x)*Ysq (ℓ x) (T x)+
          (Qsq x.p*Contact.v125 x)*(x.r*Ysq (ℓ x) (T x)+u*Ysq (ℓ x) (T x)) := by ring
    _ = _ := by rw [e,a,rr_lit x dom]

private theorem sclear_lit (x : Contact.Inputs) (dom : Contact.Sweep.Domain x)
    (cond : (RootPrefix.PZA x.z x.a).eval x.p=0) (u : ℝ) (nu0 : u≠0) :
    CompactSquare.Sclear x.p (ℓ x) (μ x) u=Dsq x.p*oldLambda x*(S x).eval u := by
  have e := OldOrdinary.first_difference x.p (s0 x) (s2 x) u (livep x dom) (livep6 x dom) (liveH x dom)
  rw [←firstP_at,←b_at,←P_at,←s_at x u (solved_s1 x dom cond)] at e
  change _=oldLambda x*u*(S x).eval u at e
  apply (mul_left_cancel₀ nu0 : _)
  calc
    _ = Dsq x.p*((I (P x)).eval u-(B x).eval u*(P x).eval u) := by
      rw [firstP_at,b_lit,P_at]
      simp only [CompactSquare.Sclear,CompactSquare.D,OldOrdinary.firstPrimitive,OldOrdinary.numerator]
      field_simp [livep6 x dom]
      ring
    _ = _ := by rw [e]; ring

private theorem prim_term_sq (a : ℝ) (i : ℕ) :
    I (C a*X^i)=C ((((i+1:ℕ):ℝ)⁻¹)*a)*X^(i+1) := by
  rw [C_mul_X_pow_eq_monomial,Jacobi.primitive_monomial,C_mul_X_pow_eq_monomial]

private theorem third_p (x : Contact.Inputs) (u : ℝ) :
    (I (I (I (P x)))).eval u=u^6/120+x.p*u^5/60+(x.p^2/(x.p+6))*u^4/24 := by
  have shape : P x=C (x.p^2/(x.p+6))*X^1+C x.p*X^2+C 1*X^3 := by
    unfold P
    simp only [C_1]
    ring
  rw [shape]
  simp only [map_add,prim_term_sq,eval_add,eval_mul,eval_C,eval_X,eval_pow]
  norm_num
  ring

private theorem third_old (x : Contact.Inputs) (u : ℝ) (h : (S x).eval u=0)
    (bp : (B x).eval u*(polyIn0 x).eval u=(I (P x)).eval u)
    (cp : (Csource x).eval u*(polyIn0 x).eval u=(I (I (P x))).eval u) :
    (I (I (I (P x)))).eval u =
      (polyIn0 x).eval u*(u^3/120-u^2*(B x).eval u/10+u*(Csource x).eval u/2) := by
  calc
    _ = u^3*(P x).eval u/120-u^2*(I (P x)).eval u/10+u*(I (I (P x))).eval u/2 := by
      rw [third_p,P_at,firstP_at,secondP_at]
      unfold OldOrdinary.numerator OldOrdinary.firstPrimitive OldOrdinary.secondPrimitive
      ring
    _ = _ := by
      have pp := pg_at x u
      rw [h,mul_zero,add_zero] at pp
      rw [←pp,←bp,←cp]
      ring

private theorem three_unit (x : Contact.Inputs) (dom : Contact.Sweep.Domain x) :
    (I (P x)).eval 1=(2*x.p+3)*(5*x.p+6)/(12*(x.p+6)) ∧
    (I (I (P x))).eval 1=(x.p+1)*(5*x.p+6)/(20*(x.p+6)) ∧
    (I (I (I (P x)))).eval 1=(x.p+1)*(7*x.p+6)/(120*(x.p+6)) := by
  rw [firstP_at,secondP_at,third_p]
  simp only [OldOrdinary.firstPrimitive,OldOrdinary.secondPrimitive,one_pow,mul_one]
  constructor
  · field_simp [livep6 x dom]; ring
  constructor
  · field_simp [livep6 x dom]; ring
  · field_simp [livep6 x dom]; ring

/-- Actual coefficients of the two explicit source products. -/
noncomputable def deltaWeight (x : Contact.Inputs) :=
  oldLambda x*(Usq x.p (T x)/Qsq x.p)

theorem wedge_spelling (x : Contact.Inputs) (dom : Contact.Sweep.Domain x) :
    Contact.WedgeGuard.multiplier x=Ysq (ℓ x) (T x)+Asq x.p (ℓ x) (T x)/Qsq x.p := by
  have h : Contact.v125 x=Asq x.p (ℓ x) (T x)/Qsq x.p := by
    apply (eq_div_iff (q_lit x dom)).2
    rw [mul_comm]
    exact (l2_clear x dom).2
  simp only [Contact.WedgeGuard.multiplier,CompactSquare.Y,v116_eq,h]

private theorem rhs_form (x : Contact.Inputs) (dom : Contact.Sweep.Domain x)
    (cond : (RootPrefix.PZA x.z x.a).eval x.p=0)
    (u : ℝ) (sp : u=1 ∨ (S x).eval u=0) :
    let g := (polyIn0 x).eval u
    let b := (B x).eval u
    let c := (Csource x).eval u
    deltaWeight x*(deltaSource x).eval u+Contact.WedgeGuard.multiplier x*(Wsource x).eval u =
      g*(Usq x.p (T x)/Qsq x.p*((u-1)*(b^2-(1+ℓ x)*c)-b*c)+
        Contact.WedgeGuard.multiplier x*(u-1)*c)+
      Osq x.p (ℓ x) (T x)/Qsq x.p*(I (I (I (P x)))).eval u := by
  obtain ⟨d,w⟩ := square_primitive_reads x dom cond u sp
  dsimp only at d w ⊢
  rw [slope_lit] at d
  let q := Qsq x.p
  let al := Usq x.p (T x)
  let y := Ysq (ℓ x) (T x)
  let a := Asq x.p (ℓ x) (T x)
  let f := Contact.WedgeGuard.multiplier x
  let o := Osq x.p (ℓ x) (T x)
  have fa : q*f=q*y+a := by
    change q*(Contact.WedgeGuard.multiplier x)=_
    rw [wedge_spelling x dom, mul_add, mul_comm q (a/q),div_mul_cancel₀ _ (q_lit x dom)]
  have combine : al/q*(1+2*ℓ x)-f*(2+T x)=o/q := by
    apply (eq_div_iff (q_lit x dom)).2
    calc
      _ = ((al/q)*q)*(1+2*ℓ x)-(q*f)*(2+T x) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ (q_lit x dom),fa]; exact CompactSquare.omega_eq _ _ _
  unfold deltaWeight
  rw [show oldLambda x*(al/q)*(deltaSource x).eval u=(al/q)*(oldLambda x*(deltaSource x).eval u) by ring,d,w]
  rw [←combine]
  ring

private theorem unit_lhs (y r t b c g ip ipp d : ℝ)
    (nt : t≠0) (hb : b≠0) (hg : g≠0) (rel : (1-r)*y= -t*b)
    (f : b*g=ip) (s : c*g=ipp) (ld : (1-r)*d= -(1+t)*c) :
    g*(1-r)*d^2= -y*(1+t)^2*ipp^2/(t*ip) := by
  rw [←f,←s]
  apply (eq_div_iff (mul_ne_zero nt (mul_ne_zero hb hg))).2
  have e : t*b= -((1-r)*y) := by linear_combination rel
  calc
    _ = g^2*(1-r)*d^2*(t*b) := by ring
    _ = -(g^2)*y*((1-r)*d)^2 := by rw [e]; ring
    _ = _ := by rw [ld]; ring

/-- All four actual sample identities, proved separately at the
three roots of S and the physical unit site. -/
theorem second_square_sample (x : Contact.Inputs) (dom : Contact.Sweep.Domain x)
    (cond : (RootPrefix.PZA x.z x.a).eval x.p=0)
    (first : (RootPrefix.FZAP x.z x.a x.p).eval x.r=0)
    (u : ℝ) (nu0 : u≠0) (sp : u=1 ∨ (S x).eval u=0) :
    (polyIn0 x).eval u*(u-x.r)*((DL x).eval u)^2 =
      deltaWeight x*(deltaSource x).eval u+Contact.WedgeGuard.multiplier x*(Wsource x).eval u := by
  obtain ⟨bp,cp,_⟩ := ordinary_actual x dom cond u sp
  have rhs := rhs_form x dom cond u sp
  dsimp only at rhs
  rw [rhs]
  rcases sp with hu | hs
  · subst u
    let g := (polyIn0 x).eval 1
    let b := (B x).eval 1
    let c := (Csource x).eval 1
    let r := x.r
    let t := T x
    let y := Ysq (ℓ x) t
    let d := (DL x).eval 1
    have hg : g≠0 := by
      dsimp only [g]
      rw [pg_at]
      exact pg_live x dom 1 (by rw [modulus_at,sub_self,zero_mul])
    have hb : b≠0 := by dsimp only [b]; rw [b_at]; exact liveB1 x dom
    have rel : (1-r)*y= -t*b := by
      have z := rr_lit x dom
      have e := b_lit x 1
      simp only [mul_one] at e
      dsimp only [r,y,t,CompactSquare.Y,CompactSquare.R,b] at z ⊢
      rw [e]
      linear_combination -z
    have nt : t≠0 := by
      have r1 : x.r≠1 := by
        have h := (Contact.Sweep.b3.covers_iff _).1 dom.r
        have upper : Contact.Sweep.b3.upperPoint<1 := by norm_num [Contact.Sweep.b3,Box.upperPoint,scale]
        exact (h.2.trans_lt upper).ne
      exact div_ne_zero (sub_ne_zero.mpr r1) (liveBr x dom)
    have ld : (1-r)*d= -(1+t)*c := by
      change (1-x.r)*(DL x).eval 1=_
      rw [←L2_deflate x dom first]
      simp only [L2,eval_sub,eval_mul,eval_X,eval_one,eval_smul,smul_eq_mul,sub_self,zero_mul,zero_sub]
      dsimp only [t,c]; ring
    obtain ⟨fp,fc,fj⟩ := three_unit x dom
    have lhs := unit_lhs y r t b c g ((I (P x)).eval 1) ((I (I (P x))).eval 1) d nt hb hg rel bp cp ld
    have nf : 5*x.p+6≠0 := by
      intro ne
      rw [ne,mul_zero,zero_div] at fp
      have zz := bp.trans fp
      exact (mul_ne_zero hb hg) zz
    rw [fp,fc] at lhs
    have e := CompactSquare.unit_square x.p (ℓ x) (μ x) t (livep6 x dom) (live2p3 x dom) nf nt
    rw [literal_driver x dom first,mul_zero,zero_div] at e
    rw [lhs,sub_eq_zero.mp e,←fj,←fc,←cp,b_lit x 1]
    ring
  · have p := CompactSquare.on_old_root x.p (ℓ x) (μ x) (T x) u x.r
      ((B x).eval u) ((Csource x).eval u) ((DL x).eval u)
      (q_lit x dom) (y_lit x dom) (b_lit x u) (c_clear x dom u) (rr_lit x dom) (dl_clear x dom u)
      (by rw [sclear_lit x dom cond u nu0,hs,mul_zero]) (literal_driver x dom first)
    rw [wedge_spelling x dom,third_old x u hs bp cp]
    calc
      _ = (polyIn0 x).eval u*((u-x.r)*((DL x).eval u)^2) := by ring
      _ = _ := by rw [p]; ring

/-- The literal second surplus marker vanishes once the four
ordinary clocks are specified in their actual root classes. -/
theorem actual_second_marker (x : Contact.Inputs) (dom : Contact.Sweep.Domain x)
    (cond : (RootPrefix.PZA x.z x.a).eval x.p=0)
    (first : (RootPrefix.FZAP x.z x.a x.p).eval x.r=0)
    (mark : Contact.value x=0)
    (sites : Fin 4→ℝ) (distinct : Function.Injective sites)
    (nonzero : ∀ i, sites i≠0) (whereSite : ∀ i, sites i=1 ∨ (S x).eval (sites i)=0) :
    (Hmark x).eval (Contact.secondRootClock x)=0 :=
  actual_mark_of_square x dom cond first mark (deltaWeight x) (Contact.WedgeGuard.multiplier x)
    (Contact.WedgeGuard.multiplier_live dom) sites distinct whereSite
    (fun i => second_square_sample x dom cond first (sites i) (nonzero i) (whereSite i))

/-- The second short ghost row has its missing degree-two read
after the two actual square solves. Γ(s)=0 is isolated in the
construction of the marker, rather than used as a generic-field claim. -/
theorem second_V_surplus (x : Contact.Inputs) (α β : ℝ)
    (mark : (Hmark x).eval (Contact.secondRootClock x)=0)
    (zero : α+β+kappa x*(Ksource x).eval (Contact.secondRootClock x) =
      (B x).eval (Contact.secondRootClock x))
    (one : α*x.r+β*Contact.secondRootClock x+kappa x*(Ksource x).eval (Contact.secondRootClock x) =
      Contact.secondRootClock x*(B x).eval (Contact.secondRootClock x)-(Csource x).eval (Contact.secondRootClock x)) :
    α*x.r^2+β*(Contact.secondRootClock x)^2+kappa x*(Ksource x).eval (Contact.secondRootClock x) =
      (Lambda x).eval (Contact.secondRootClock x) := by
  let s := Contact.secondRootClock x
  apply OldGhost.second_surplus x.r s α β (kappa x*(Ksource x).eval s)
    ((B x).eval s) ((Csource x).eval s) ((Lambda x).eval s) zero one
  have m := sub_eq_zero.mp (by
    simpa only [Hmark,eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C,eval_one] using mark)
  change s^2*(B x).eval s-(x.r+s)*(Csource x).eval s+
    (x.r-1)*(s-1)*(kappa x*(Ksource x).eval s)=(Lambda x).eval s
  linear_combination m

end RKResearch.Certified.Graded.DualMoment11.FourSample

#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.actual_second_marker

#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.second_V_surplus
