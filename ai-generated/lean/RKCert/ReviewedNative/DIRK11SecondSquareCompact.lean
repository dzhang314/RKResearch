module

public import RKCert.ReviewedNative.DIRK11RealMobiusDriver

@[expose] public section

/-! Compact exact second-square calculation. On S=0 use P_g=P and
I³P=X³P/120-X²IP/10+X I²P/2; at X=1 use the three scalar primitives.
The proof never expands a generic four-dimensional inverse. -/
namespace RKResearch.Certified.Graded.DualMoment11.FourSample.CompactSquare

noncomputable def Y (l t : ℝ) := 1-l*t
noncomputable def R (m t : ℝ) := 1-m*t
noncomputable def D (p : ℝ) := p+6
noncomputable def Q (p : ℝ) := 10*(2*p+3)
noncomputable def A (p l t : ℝ) := Q p*l-(1+t)*((8*p+6)*l-p)
noncomputable def E (p l m t : ℝ) := Q p*(-m-l)-(1+t)*(-(8*p+6)*m-2*p*l+p)
noncomputable def cnum (p l m u : ℝ) := ((8*p+6)*u-2*p)*(l*u-m)-p*u*(u-1)
noncomputable def U (p t : ℝ) := (t-4)*(p*(t-3)-6)
noncomputable def Omega (p l t : ℝ) := -6*(5*p+6)*(t+1)*Y l t

noncomputable def Sclear (p l m u : ℝ) :=
  D p*(1/4-l)*u^3+D p*(p/3-l*p+m)*u^2+
    ((1/2-l)*p^2+D p*m*p)*u+m*p^2

noncomputable def h0 (p l m t : ℝ) :=
  18*l^3*m*p*t^2+30*l^3*m*t^2+2*l^3*p*t^2-18*l^3*p*t-30*l^3*t-
  4*l^2*m*p*t^2-18*l^2*m*p*t-30*l^2*m*t-l^2*p*t^2+5*l^2*p*t+
  6*l^2*p+6*l^2*t+6*l^2+2*l*m*p*t^2-8*l*m*p*t+
  24*l*m*p-12*l*m*t+48*l*m-m^2*p*t^2+7*m^2*p*t-
  12*m^2*p+6*m^2*t-24*m^2-2*m*p
noncomputable def h1 (p l m t : ℝ) :=
  18*l^3*p*t+30*l^3*t+12*l^2*m*p*t+24*l^2*m*t+7*l^2*p*t-
  30*l^2*p+6*l^2*t-54*l^2-16*l*m*p*t-12*l*m*t+m*p*t+9*m*p+6*m-p
noncomputable def h2 (p l : ℝ) := (4*l-1)*(3*l*p+6*l-p)

noncomputable def Gnum (p l m u : ℝ) :=
  Q p*(u-1)*(l*u-m)^2-(u-1)*(1+l)*cnum p l m u-(l*u-m)*cnum p l m u
noncomputable def Jnum (p l m u : ℝ) :=
  Q p*(u^3/120-u^2*(l*u-m)/10)+u*cnum p l m u/2

/-- Single exact cleared cubic identity. The terms with Sclear and
the affine first driver are the only residuals. -/
theorem cubic_square (p l m t u : ℝ) :
    (u*Y l t-R m t)*(E p l m t*Y l t+A p l t*(R m t+u*Y l t))^2-
      (Y l t)^3*(U p t*Gnum p l m u+(Q p*Y l t+A p l t)*(u-1)*cnum p l m u+
        Omega p l t*Jnum p l m u) =
      6*(t+1)*(Y l t)^4*Sclear p l m u-
        mobiusDriver p l m t*(h0 p l m t+h1 p l m t*Y l t*u+h2 p l*(Y l t)^2*u^2) := by
  simp only [E,A,Q,D,R,Y,U,cnum,Gnum,Jnum,Omega,Sclear,mobiusDriver,h0,h1,h2]
  ring

private theorem fourth_ratio (p d f k t : ℝ) (nd : d≠0) (nf : f≠0) (nk : k≠0) (nt : t≠0) :
    (((p+1)*f/(20*d))^2)/(t*(k*f/(12*d)))=3*(p+1)^2*f/(100*t*d*k) := by
  field_simp [nd,nf,nk,nt]
  ring

private theorem combine_one (p l m t d f k : ℝ) (nd : d≠0) (nk : k≠0) (nt : t≠0) (nf : f≠0) :
    -(Y l t)*(1+t)^2*(3*(p+1)^2*f/(100*t*d*k))-
      (Omega p l t/(10*k)*((p+1)*(7*p+6)/(120*d))-
        U p t/(10*k)*(l-m)*((p+1)*f/(20*d))) =
      f*(p+1)*(-6*Y l t*(1+t)^2*(p+1)+
        t*(5*p+6)*(t+1)*Y l t*(7*p+6)/f+t*U p t*(l-m))/(200*t*d*k) := by
  field_simp [nd,nk,nt,nf]
  simp only [Omega]
  ring

/-- The one remaining ordinary point is an explicit scalar identity.
It uses the same first driver and a separate live t denominator. -/
theorem unit_square (p l m t : ℝ) (np : p+6≠0) (nq : 2*p+3≠0)
    (nf : 5*p+6≠0) (nt : t≠0) :
    -(Y l t)*(1+t)^2*((p+1)*(5*p+6)/(20*(p+6)))^2/
        (t*((2*p+3)*(5*p+6)/(12*(p+6))))-
      (Omega p l t/Q p*((p+1)*(7*p+6)/(120*(p+6)))-
        U p t/Q p*(l-m)*((p+1)*(5*p+6)/(20*(p+6)))) =
      -(p+1)*(5*p+6)*mobiusDriver p l m t/(200*t*(p+6)*(2*p+3)) := by
  rw [mul_div_assoc,fourth_ratio p (p+6) (5*p+6) (2*p+3) t np nf nq nt]
  rw [Q,combine_one p l m t (p+6) (5*p+6) (2*p+3) np nq nt nf]
  have h : -6*Y l t*(1+t)^2*(p+1)+
      t*(5*p+6)*(t+1)*Y l t*(7*p+6)/(5*p+6)+t*U p t*(l-m)=-mobiusDriver p l m t := by
    rw [show t*(5*p+6)*(t+1)*Y l t*(7*p+6)/(5*p+6)=
        t*(t+1)*Y l t*(7*p+6) by
          apply (div_eq_iff nf).2
          ring]
    simp only [Y,U,mobiusDriver]
    ring
  rw [h]
  ring

/-- The otherwise apparently cubic primitive correction has a
simple coefficient multiplying its third primitive. -/
theorem omega_eq (p l t : ℝ) :
    U p t*(1+2*l)-(Q p*Y l t+A p l t)*(2+t)=Omega p l t := by
  simp only [U,Q,Y,A,Omega]
  ring

/-- Pull the cleared cubic back to an ordinary root using only its live
denominator and three *scaled* substitutions. -/
theorem on_old_root (p l m t u r b c d : ℝ) (nQ : Q p≠0) (nY : Y l t≠0)
    (br : b=l*u-m) (cr : Q p*c=cnum p l m u)
    (rr : r*Y l t=R m t)
    (dr : (Q p*Y l t)*d=E p l m t*Y l t+A p l t*(R m t+u*Y l t))
    (zeroS : Sclear p l m u=0) (zeroD : mobiusDriver p l m t=0) :
    (u-r)*d^2 = U p t/Q p*((u-1)*(b^2-(1+l)*c)-b*c)+
      (Y l t+A p l t/Q p)*(u-1)*c+
      Omega p l t/Q p*(u^3/120-u^2*b/10+u*c/2) := by
  let q := Q p
  let y := Y l t
  let v := U p t
  let w := Omega p l t
  let a := A p l t
  let g := (u-1)*(b^2-(1+l)*c)-b*c
  let j := u^3/120-u^2*b/10+u*c/2
  have gu : q*g=Gnum p l m u := by
    unfold g Gnum
    rw [←br,←cr]
    ring
  have ju : q*j=Jnum p l m u := by
    unfold j Jnum
    rw [←br,←cr]
    ring
  have lhs : ((u-r)*y)*((q*y)*d)^2=
      (u*y-R m t)*(E p l m t*y+a*(R m t+u*y))^2 := by
    rw [dr]
    congr 1
    rw [sub_mul,rr]
  have fc (a : ℝ) : q*(a/q)=a := by rw [mul_comm,div_mul_cancel₀ _ nQ]
  have e := cubic_square p l m t u
  simp only [zeroS,zeroD,mul_zero,zero_mul,sub_zero,sub_eq_zero] at e
  change _ = v/q*g+(y+a/q)*(u-1)*c+w/q*j
  apply (mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 nQ) (pow_ne_zero 3 nY)) : _)
  change ((u-r)*d^2)*(q^2*y^3)=_
  calc
    _ = ((u-r)*y)*((q*y)*d)^2 := by ring
    _ = _ := lhs
    _ = y^3*(v*Gnum p l m u+(q*y+a)*(u-1)*cnum p l m u+w*Jnum p l m u) := e
    _ = (v/q*g+(y+a/q)*(u-1)*c+w/q*j)*(q^2*y^3) := by
      calc
        _ = y^3*((q*(v/q))*(q*g)+(q*y+q*(a/q))*(u-1)*(q*c)+(q*(w/q))*(q*j)) := by
          have cc : q*c=cnum p l m u := cr
          simp only [fc,gu,cc,ju]
        _ = _ := by ring

end RKResearch.Certified.Graded.DualMoment11.FourSample.CompactSquare

#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.CompactSquare.cubic_square
#print axioms RKResearch.Certified.Graded.DualMoment11.FourSample.CompactSquare.unit_square
