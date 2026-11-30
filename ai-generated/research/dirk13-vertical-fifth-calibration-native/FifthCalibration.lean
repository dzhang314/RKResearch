module

public import PrefixCalibration
public import UniformAmplitude
public import VerticalFifthGate
public import PivotCoeffs

@[expose] public section
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
namespace RKCert.DIRK13FifthCalibration
open RKCert.DIRK13RankOne RKCert.DIRK13SignedChronology RKCert.DIRK13VerticalFourth
open RKCert.DIRK13VerticalFifth RKCert.DIRK13VerticalPrefix
variable {K : Type u} [Lean.Grind.Field K] {s : Nat}

private theorem cancel {x y : K} (nz:x≠0) (v:x*y=0):y=0:=by
  have hi:=Lean.Grind.Field.mul_inv_cancel nz
  calc _=(x*x⁻¹)*y:=by rw [hi];grind
       _=x⁻¹*(x*y):=by grind
       _=0:=by rw [v];grind
private theorem cancelEq {x a b : K} (nz:x≠0) (e:x*a=x*b):a=b:=by
  have h:x*(a-b)=0:=calc _=x*a-x*b:=by grind
                          _=0:=by rw [e];grind
  have:=cancel nz h;grind
private theorem pn {a b : K} (na:a≠0) (nb:b≠0):a*b≠0:=fun e=>nb (cancel na e)

def Cub (f:K→K):=∃ a b c d, ∀z,f z=a+b*z+c*z^2+d*z^3

/-- Four actual distinct site samples determine a degree-≤3 correction;
the order of those samples plays no role in this interpolation step. -/
theorem cubic_four (f g:K→K) (t u x:K) (dt:t-1≠0) (du:u-1≠0) (dtu:t-u≠0)
    (x1:1-x≠0) (xt:t-x≠0) (xu:u-x≠0) (df:Cub f) (dg:Cub g)
    (h1:f 1=g 1) (ht:f t=g t) (hu:f u=g u) (hx:f x=g x) : ∀z,f z=g z := by
  obtain ⟨a,b,c,d,fe⟩:=df;obtain ⟨e,h,i,j,ge⟩:=dg
  let Q:=fun z=>(b-h)+(c-i)*(z+x)+(d-j)*(z^2+z*x+x^2)
  have dif (z:K):f z-g z=(z-x)*Q z:=calc
    _=(f z-g z)-(f x-g x):=by rw [hx];grind
    _=_:=by simp only [fe,ge,Q];grind
  have zero (z:K) (ne:z-x≠0) (same:f z=g z):Q z=0:=by
    apply cancel ne;rw [←dif z,same];grind
  have dq:Quad Q:=⟨b-h+(c-i)*x+(d-j)*x^2,c-i+(d-j)*x,d-j,fun z=>by dsimp [Q];grind⟩
  have q:=quadratic_three Q (fun _=>0) t u dt du dtu dq
    ⟨0,0,0,fun z=>by grind⟩ (zero 1 x1 h1) (zero t xt ht) (zero u xu hu)
  intro z;have e:=dif z;rw [q z] at e;grind

private theorem two_old_relations (t:K) :
    cCore t 1=aa t*vv t*aCore t 1 ∧ eCore t 1= -(aa t)*vv t*bCore t 1 ∧
    cCore t t= -(bb t)*vv t*aCore t t ∧ eCore t t=bb t*vv t*bCore t t := by
  simp only [cCore,eCore,aCore,bCore,aa,bb,vv];grind

private theorem pivot_fits (t x:K) (xe:theta t x=0) :
    (dd t)^3*x^2*aCore t x= -8*(t+1)*t^2*cCore t x ∧
    (dd t)^3*x^2*bCore t x=8*(t+1)*t^2*eCore t x := by
  have e:(dd t)^3*x^2*aCore t x+8*(t+1)*t^2*cCore t x=theta t x*pivotA t x:=by
    simp only [aCore,cCore,dd,theta,pivotA];grind
  have f:(dd t)^3*x^2*bCore t x-8*(t+1)*t^2*eCore t x=theta t x*pivotB t x:=by
    simp only [bCore,eCore,dd,theta,pivotB];grind
  rw [xe] at e f;grind

structure Ratios (t u x g G:K) : Prop where
  clock : theta t x=0
  g2 : 2*bb t*(t-u)*g=t^2*aa t*uu u
  g4 : (dd t)^3*gap u x*G=4*aa t*uu u*(t+1)*vv t*t^2

theorem all_samples (t u x g G:K) (dd0:dd t≠0) (b2:(2:K)*bb t≠0) (p:Ratios t u x g G) :
    2*sr1 t u 1=sb1 t u 1 ∧ 2*sr2 t u 1=sb2 t u 1 ∧
    sr1 t u t=g*sb1 t u t ∧ sr2 t u t=g*sb2 t u t ∧
    sb1 t u u=0 ∧ sb2 t u u=0 ∧ sr1 t u x=G*sb1 t u x ∧ sr2 t u x=G*sb2 t u x:=by
  obtain ⟨ca,eb,ct,et⟩:=two_old_relations t
  obtain ⟨r0,r1⟩:=pivot_fits t x p.clock
  have d3:(dd t)^3≠0:=by have nz:=pn (pn dd0 dd0) dd0;intro e;apply nz;grind
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [sr1,sb1,pa,pc0,gap,uu,ca];grind
  · simp only [sr2,sb2,pb,pe,gap,uu,eb];grind
  · calc _= -2*(t^2*aa t*uu u)*cCore t t:=by rw [ct];simp only [sr1,pa];grind
         _= -2*(2*bb t*(t-u)*g)*cCore t t:=by rw [p.g2]
         _=_:=by simp only [sb1,pc0,gap];grind
  · apply cancelEq b2
    calc _= -10*uu u*(t^2*aa t*uu u)*eCore t t:=by rw [et];simp only [sr2,pb];grind
         _= -10*uu u*(2*bb t*(t-u)*g)*eCore t t:=by rw [p.g2]
         _=_:=by simp only [sb2,pe,gap];grind
  · simp only [sb1,gap];grind
  · simp only [sb2,gap];grind
  · apply cancelEq d3
    calc _=pa t u*((dd t)^3*x^2*aCore t x):=by simp only [sr1];grind
         _=pc0 t*(4*aa t*uu u*(t+1)*vv t*t^2)*cCore t x:=by rw [r0];simp only [pa,pc0];grind
         _=pc0 t*((dd t)^3*gap u x*G)*cCore t x:=by rw [p.g4]
         _=_:=by simp only [sb1];grind
  · apply cancelEq d3
    calc _=pb t u*((dd t)^3*x^2*bCore t x):=by simp only [sr2];grind
         _=pe u*(4*aa t*uu u*(t+1)*vv t*t^2)*eCore t x:=by rw [r1];simp only [pb,pe];grind
         _=pe u*((dd t)^3*gap u x*G)*eCore t x:=by rw [p.g4]
         _=_:=by simp only [sb2];grind

private theorem cubic_scale (w:K) {h:K→K} (p:Cub h):Cub (fun z=>w*h z):=by
  obtain ⟨a,b,c,d,he⟩:=p
  exact ⟨w*a,w*b,w*c,w*d,fun z=>by change w*h z=_;rw [he];grind⟩
private theorem model_head (t u:K) : Cub (sb1 t u) ∧ Cub (sb2 t u):=by
  have hc (z:K):cCore t z=cC0 t+cC1 t*z+cC2 t*z^2:=by
    simp only [cCore,cC0,cC1,cC2];grind
  have he (z:K):eCore t z=cE0 t+cE1 t*z+cE2 t*z^2:=by
    simp only [eCore,cE0,cE1,cE2];grind
  constructor
  · exact ⟨-pc0 t*u*cC0 t,pc0 t*(cC0 t-u*cC1 t),pc0 t*(cC1 t-u*cC2 t),
      pc0 t*cC2 t,fun z=>by simp only [sb1,gap,hc];grind⟩
  · exact ⟨-pe u*u*cE0 t,pe u*(cE0 t-u*cE1 t),pe u*(cE1 t-u*cE2 t),
      pe u*cE2 t,fun z=>by simp only [sb2,gap,he];grind⟩

structure FourLines (y v h:Vec K s) (i j r k:Fin s) (t u x half g G:K) : Prop where
  o1 : i.val≤k.val
  o2 : j.val≤k.val
  o3 : r.val≤k.val
  y1:y i=1
  y2:y j=t
  y3:y r=u
  y4:y k=x
  h1:h i=v i*half
  h2:h j=v j*g
  v3:v r=0
  h4:h k=v k*G
  n1:h i≠0
  n2:h j≠0
  n3:h r≠0
  n4:h k≠0

/-- Each scaled cubic head gap is uniquely determined by its own finite
physical null-feature projection at the four observed lines. -/
private theorem fit_head (N:Mat K s) (y v h:Vec K s) (i j r k:Fin s)
    (t u x g G half:K) (f:ReadPair K) (sr sb:K→K)
    (two:2*half=1) (dt:t-1≠0) (du:u-1≠0) (dtu:t-u≠0)
    (x1:1-x≠0) (xt:t-x≠0) (xu:u-x≠0)
    (hn:Lower N) (pay:Paid N y v h f) (zero:NullBefore k (feature y v h f.M f.Q))
    (lines:FourLines y v h i j r k t u x half g G)
    (deg:Cub (headGap f)) (d2:Cub sb) (fr:∀z,gapScale t u*scalarGap f z=sr z)
    (p1:2*sr 1=sb 1) (pt:sr t=g*sb t) (pu:sb u=0) (px:sr x=G*sb x) :
    ∀z,gapScale t u*headGap f z=sb z := by
  have point (l:Fin s) (ok:l.val≤k.val) :
      h l*(gapScale t u*headGap f (y l))=v l*sr (y l):=by
    have e:=null_read_projection N y v h l f hn pay (by intro a ha;exact zero a (by omega))
    calc _=gapScale t u*(h l*headGap f (y l)):=by grind
         _=v l*(gapScale t u*scalarGap f (y l)):=by rw [←e];grind
         _=_:=by rw [fr]
  have n1:=point i lines.o1;have n2:=point j lines.o2;have n3:=point r lines.o3;have n4:=point k (by omega)
  rw [lines.y1] at n1;rw [lines.y2] at n2;rw [lines.y3] at n3;rw [lines.y4] at n4
  apply cubic_four _ _ t u x dt du dtu x1 xt xu (cubic_scale _ deg) d2
  · apply cancelEq lines.n1
    calc _=v i*sr 1:=n1
         _=(v i*half)*(2*sr 1):=by calc _=v i*(2*half)*sr 1:=by rw [two];grind
                                        _=_:=by grind
         _=_:=by rw [←lines.h1,p1]
  · apply cancelEq lines.n2;calc _=v j*sr t:=n2
                                _=_:=by rw [pt,lines.h2];grind
  · apply cancelEq lines.n3;calc _=v r*sr u:=n3
                                _=_:=by rw [lines.v3,pu];grind
  · apply cancelEq lines.n4;calc _=v k*sr x:=n4
                                _=_:=by rw [px,lines.h4];grind

theorem fifth_head_table (N:Mat K s) (y v h:Vec K s) (i j r k:Fin s)
    (t u x g G half:K) (f q:ReadPair K)
    (two:2*half=1) (dt:t-1≠0) (du:u-1≠0) (dtu:t-u≠0)
    (x1:1-x≠0) (xt:t-x≠0) (xu:u-x≠0) (dd0:dd t≠0) (b2:(2:K)*bb t≠0)
    (hn:Lower N) (pf:Paid N y v h f) (pq:Paid N y v h q)
    (zf:NullBefore k (feature y v h f.M f.Q)) (zq:NullBefore k (feature y v h q.M q.Q))
    (lines:FourLines y v h i j r k t u x half g G) (ratio:Ratios t u x g G)
    (df:Cub (headGap f)) (dq:Cub (headGap q))
    (sf:∀z,gapScale t u*scalarGap f z=sr1 t u z)
    (sq:∀z,gapScale t u*scalarGap q z=sr2 t u z) : ∀ z, GapData t u z f q := by
  obtain ⟨r1,r2,t1,t2,z1,z2,x_1,x_2⟩:=all_samples t u x g G dd0 b2 ratio
  obtain ⟨m1,m2⟩:=model_head t u
  have hf:=fit_head N y v h i j r k t u x g G half f _ _ two dt du dtu x1 xt xu hn pf zf lines df m1 sf r1 t1 z1 x_1
  have hq:=fit_head N y v h i j r k t u x g G half q _ _ two dt du dtu x1 xt xu hn pq zq lines dq m2 sq r2 t2 z2 x_2
  exact fun z=>⟨sf z,sq z,hf z,hq z⟩

def modelPoly (t u z:K) := uu u*(4*t^2*(t+1)-8*t*(t-1)^2*z+(t-1)^2*(t+1)*z^2)
def lam (t:K):=2*bb t*dd t

/-- The true interpolant of (Y-u)h/v at the three old scalar rows is
forced, including at an exceptional fourth slope. -/
theorem p_from_copies (t u x g G half a b c:K)
    (two:(2:K)≠0) (hf:2*half=1) (dd0:dd t≠0) (dt:t-1≠0)
    (dx:x-1≠0) (dtx:t-x≠0) (rat:Ratios t u x g G)
    (s1:a+b*1+c*1^2=(1-u)*half) (st:a+b*t+c*t^2=(t-u)*g)
    (sx:a+b*x+c*x^2=(x-u)*G) :
    lam t*a=4*uu u*t^2*(t+1) ∧ lam t*b= -8*uu u*t*(t-1)^2 ∧
    lam t*c=uu u*(t-1)^2*(t+1) := by
  have xeq:dd t*x= -2*t*(t+1):=calc
    _=theta t x-2*t*(t+1):=by simp only [theta,dd];grind
    _=_:=by rw [rat.clock];grind
  have d2:(dd t)^2≠0:=by intro v;have n:=pn dd0 dd0;apply n;grind
  have atAll : ∀z,lam t*(a+b*z+c*z^2)=modelPoly t u z := by
    apply quadratic_three _ _ t x dt dx dtx
      ⟨lam t*a,lam t*b,lam t*c,fun z=>by grind⟩
      ⟨uu u*(4*t^2*(t+1)),uu u*(-8*t*(t-1)^2),uu u*((t-1)^2*(t+1)),
        fun z=>by simp only [modelPoly];grind⟩
    · change lam t*(a+b*1+c*1^2)=_;rw [s1]
      calc _= -bb t*dd t*uu u*(2*half):=by simp only [lam,uu];grind
           _=_:=by rw [hf];simp only [bb,dd,modelPoly];grind
    · change lam t*(a+b*t+c*t^2)=_;rw [st]
      calc _=dd t*(2*bb t*(t-u)*g):=by simp only [lam];grind
           _=_:=by rw [rat.g2];simp only [dd,aa,modelPoly];grind
    · change lam t*(a+b*x+c*x^2)=_;rw [sx]
      apply cancelEq d2
      calc
        _=2*bb t*((dd t)^3*gap u x*G):=by simp only [lam,gap];grind
        _=uu u*(4*t^2*(t+1)*(dd t)^2-8*t*(t-1)^2*(-2*t*(t+1))*dd t+
          (t-1)^2*(t+1)*(-2*t*(t+1))^2):=by rw [rat.g4];simp only [aa,bb,dd,vv];grind
        _=uu u*(4*t^2*(t+1)*(dd t)^2-8*t*(t-1)^2*(dd t*x)*dd t+
          (t-1)^2*(t+1)*(dd t*x)^2):=by rw [xeq]
        _=_:=by simp only [modelPoly];grind
  have a0:=atAll 0;have a1:=atAll 1;have am:=atAll (-1)
  have ac:lam t*a=4*uu u*t^2*(t+1):=calc _=lam t*(a+b*0+c*0^2):=by grind
                                           _=_:=by rw [a0];simp only [modelPoly];grind
  refine ⟨ac,?_,?_⟩
  · apply cancelEq two
    calc _=lam t*(a+b*1+c*1^2)-lam t*(a+b*(-1)+c*(-1)^2):=by grind
         _=_:=by rw [a1,am];simp only [modelPoly];grind
  · apply cancelEq two
    calc _=lam t*(a+b*1+c*1^2)+lam t*(a+b*(-1)+c*(-1)^2)-2*(lam t*(a+b*0+c*0^2)):=by grind
         _=_:=by rw [a1,am,a0];simp only [modelPoly];grind

/-- Explicit formal monomial integration of M=a+bY+cY²+dY³ and of YM.
These are raw profile semantics, not a precomputed gap or interpolation
table. There is no normalization by an arbitrary signed observed weight. -/
structure MonomialPrimitives (f:ReadPair K) (a b c d:K) : Prop where
  jm : ∀z,60*f.JM z=60*a*z+30*b*z^2+20*c*z^3+15*d*z^4
  jym : ∀z,60*f.JYM z=30*a*z^2+20*b*z^3+15*c*z^4+12*d*z^5

private theorem semantic_gap (f:ReadPair K) (a b c d:K)
    (hf:MonomialPrimitives f a b c d) (z:K) :
    60*scalarGap f z=z^2*(30*a+10*b*z+5*c*z^2+3*d*z^3) := by
  calc _=z*(60*f.JM z)-(60*f.JYM z):=by simp only [scalarGap];grind
       _=_:=by rw [hf.jm,hf.jym];grind

theorem scalar_calibration (t u x g G half a b c:K) (f q:ReadPair K)
    (two:(2:K)≠0) (hf:2*half=1) (dd0:dd t≠0) (dt:t-1≠0)
    (dx:x-1≠0) (dtx:t-x≠0) (rat:Ratios t u x g G)
    (s1:a+b*1+c*1^2=(1-u)*half) (st:a+b*t+c*t^2=(t-u)*g)
    (sx:a+b*x+c*x^2=(x-u)*G)
    (fprim:MonomialPrimitives f (-t*x) (t+(t+1)*x) (-(t+1+x)) 1)
    (qprim:MonomialPrimitives q (-a) (-b) (-c) 0) :
    (∀z,gapScale t u*scalarGap f z=sr1 t u z) ∧
    (∀z,gapScale t u*scalarGap q z=sr2 t u z) := by
  have dxn:dd t*x= -2*t*(t+1):=calc
    _=theta t x-2*t*(t+1):=by simp only [theta,dd];grind
    _=_:=by rw [rat.clock];grind
  obtain ⟨c0,c1,c2⟩:=p_from_copies t u x g G half a b c two hf dd0 dt dx dtx rat s1 st sx
  constructor
  · intro z
    have form:dd t*(30*(-t*x)+10*(t+(t+1)*x)*z+5*(-(t+1+x))*z^2+3*1*z^3)=aCore t z:=calc
      _= -30*t*(dd t*x)+10*t*dd t*z+10*(t+1)*(dd t*x)*z-
         5*(t+1)*dd t*z^2-5*(dd t*x)*z^2+3*dd t*z^3:=by grind
      _=_:=by rw [dxn];simp only [aCore,dd];grind
    calc
      _=2*aa t*bb t*uu u*dd t*vv t*(60*scalarGap f z):=by simp only [gapScale];grind
      _=pa t u*z^2*(dd t*(30*(-t*x)+10*(t+(t+1)*x)*z+5*(-(t+1+x))*z^2+3*1*z^3)):=by
        rw [semantic_gap f _ _ _ _ fprim];simp only [pa];grind
      _=_:=by rw [form];rfl
  · intro z
    have form:6*(lam t*a)+2*(lam t*b)*z+(lam t*c)*z^2=uu u*bCore t z:=by
      rw [c0,c1,c2];simp only [bCore];grind
    calc
      _=2*aa t*bb t*uu u*dd t*vv t*(60*scalarGap q z):=by simp only [gapScale];grind
      _= -5*aa t*uu u*vv t*z^2*(6*(lam t*a)+2*(lam t*b)*z+(lam t*c)*z^2):=by
        rw [semantic_gap q _ _ _ _ qprim];simp only [lam];grind
      _=_:=by rw [form];simp only [sr2,pb];grind

/-- Full original finite-row interpolation to the four later fifth-gate
entries for every candidate clock. The inputs include only the ordinary
two polynomial primitive semantics, NOT tabulated scalar or head gaps. -/
theorem true_fifth_table (N:Mat K s) (y v h:Vec K s) (i j r k:Fin s)
    (t u x g G half a b c:K) (f q:ReadPair K)
    (two:(2:K)≠0) (hf:2*half=1) (dt:t-1≠0) (du:u-1≠0) (dtu:t-u≠0)
    (x1:1-x≠0) (xt:t-x≠0) (xu:u-x≠0) (dd0:dd t≠0) (b2:(2:K)*bb t≠0)
    (hn:Lower N) (pf:Paid N y v h f) (pq:Paid N y v h q)
    (zf:NullBefore k (feature y v h f.M f.Q)) (zq:NullBefore k (feature y v h q.M q.Q))
    (lines:FourLines y v h i j r k t u x half g G) (rat:Ratios t u x g G)
    (df:Cub (headGap f)) (dq:Cub (headGap q))
    (s1:a+b*1+c*1^2=(1-u)*half) (st:a+b*t+c*t^2=(t-u)*g)
    (sx:a+b*x+c*x^2=(x-u)*G)
    (fprim:MonomialPrimitives f (-t*x) (t+(t+1)*x) (-(t+1+x)) 1)
    (qprim:MonomialPrimitives q (-a) (-b) (-c) 0) : ∀z,GapData t u z f q := by
  have dx:x-1≠0:=by intro z;apply x1;grind
  obtain ⟨sf,sq⟩:=scalar_calibration t u x g G half a b c f q two hf dd0 dt dx xt rat s1 st sx fprim qprim
  exact fifth_head_table N y v h i j r k t u x g G half f q hf dt du dtu x1 xt xu dd0 b2 hn pf pq
    zf zq lines rat df dq sf sq

#print axioms cubic_four
#print axioms all_samples
#print axioms scalar_calibration
#print axioms true_fifth_table
end RKCert.DIRK13FifthCalibration
