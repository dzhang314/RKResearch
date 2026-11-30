module

public import VerticalFourthSquare

@[expose] public section
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
namespace RKCert.DIRK13VerticalPrefix
open RKCert.DIRK13VerticalFourth RKCert.DIRK13SignedChronology RKCert.DIRK13RankOne
variable {K : Type u} [Lean.Grind.Field K]

private theorem cancel {x y : K} (hx:x≠0) (hz:x*y=0) : y=0 := by
  have hi:=Lean.Grind.Field.mul_inv_cancel hx
  calc
    _=(x*x⁻¹)*y := by rw [hi]; grind
    _=x⁻¹*(x*y) := by grind
    _=0 := by rw [hz]; grind
private theorem ceq {x a b : K} (hx:x≠0) (h:x*a=x*b) : a=b := by
  have e:x*(a-b)=0 := calc
    _=x*a-x*b := by grind
    _=0 := by rw [h]; grind
  have:=cancel hx e; grind
private theorem prodnz {x y : K} (hx:x≠0) (hy:y≠0) : x*y≠0 :=
  fun e=>hy (cancel hx e)

def Aff (f : K→K) := ∃ a b, ∀ x, f x=a+b*x
def Quad (f : K→K) := ∃ a b c, ∀ x, f x=a+b*x+c*x*x

theorem affine_two (f g : K→K) (u : K) (diff:u-1≠0) (hf:Aff f) (hg:Aff g)
    (f1:f 1=g 1) (fu:f u=g u) : ∀ x, f x=g x := by
  obtain ⟨a,b,fe⟩:=hf; obtain ⟨c,d,ge⟩:=hg
  rw [fe,ge] at f1 fu
  have e:(u-1)*(b-d)=0 := calc
    _=(a+b*u-(c+d*u))-(a+b*1-(c+d*1)) := by grind
    _=0 := by rw [fu,f1]; grind
  have:=cancel diff e
  intro x; rw [fe,ge]; grind

theorem quadratic_three (f g : K→K) (t u : K) (dt:t-1≠0) (du:u-1≠0)
    (dtu:t-u≠0) (hf:Quad f) (hg:Quad g)
    (f1:f 1=g 1) (ft:f t=g t) (fu:f u=g u) : ∀x, f x=g x := by
  obtain ⟨a,b,c,fe⟩:=hf; obtain ⟨a',b',c',ge⟩:=hg
  rw [fe,ge] at f1 ft fu
  have et:(t-1)*((b-b')+(c-c')*(t+1))=0 := calc
    _=((a+b*t+c*t*t)-(a'+b'*t+c'*t*t))-((a+b*1+c*1*1)-(a'+b'*1+c'*1*1)) := by grind
    _=0 := by rw [ft,f1]; grind
  have eu:(u-1)*((b-b')+(c-c')*(u+1))=0 := calc
    _=((a+b*u+c*u*u)-(a'+b'*u+c'*u*u))-((a+b*1+c*1*1)-(a'+b'*1+c'*1*1)) := by grind
    _=0 := by rw [fu,f1]; grind
  have zt:=cancel dt et; have zu:=cancel du eu
  have ec:(t-u)*(c-c')=0 := calc
    _=((b-b')+(c-c')*(t+1))-((b-b')+(c-c')*(u+1)) := by grind
    _=0 := by rw [zt,zu]; grind
  have:=cancel dtu ec
  intro x; rw [fe,ge]; grind

private theorem affScale (a : K) {f : K→K} (hf:Aff f) : Aff (fun x=>a*f x) := by
  obtain ⟨b,c,h⟩:=hf; exact ⟨a*b,a*c,fun x=>by change a*f x=_;rw [h x];grind⟩
private theorem quadScale (a : K) {f : K→K} (hf:Quad f) : Quad (fun x=>a*f x) := by
  obtain ⟨b,c,d,h⟩:=hf; exact ⟨a*b,a*c,a*d,fun x=>by change a*f x=_;rw [h x];grind⟩

/-- First vertical calibration WITHOUT either t−3 or 3t−1 as pivot.
These two primitive equations at the old scalar labels and K(u)=0
already enforce the entire affine hull read and the second signed head. -/
theorem primitive_forces_head (t u g : K) (k : K→K)
    (du:u-1≠0) (degree:Aff k) (h1:3*k 1=1-3*t) (hu:k u=0)
    (ht:6*g*k t=t^2*(t-3)) :
    (∀ x,3*(u-1)*k x=(3*t-1)*(x-u)) ∧
    2*(3*t-1)*(t-u)*g=t^2*(t-3)*(u-1) := by
  have eq:=affine_two (fun x=>3*(u-1)*k x) (fun x=>(3*t-1)*(x-u)) u du
    (affScale _ degree) ⟨-(3*t-1)*u,3*t-1,fun _=>by grind⟩
    (by change 3*(u-1)*k 1=(3*t-1)*(1-u)
        calc _=(u-1)*(3*k 1):=by grind
             _=_:=by rw [h1]; grind)
    (by change 3*(u-1)*k u=(3*t-1)*(u-u); rw [hu]; grind)
  refine ⟨eq,?_⟩
  calc
    _=2*g*((3*t-1)*(t-u)) := by grind
    _=2*g*(3*(u-1)*k t) := by rw [eq t]
    _=(6*g*k t)*(u-1) := by grind
    _=_ := by rw [ht]

/-- Degree witnesses for the actual four nonlinear-looking scaled entries;
only K and p are affine; H and L are unrestricted quadratics. -/
private theorem modelK (t u : K) : Aff (sK t u) := by
  exact ⟨-4*aa t*(bb t)^2*u,4*aa t*(bb t)^2,fun x=>by simp only [sK,gap];grind⟩
private theorem modelP (t u : K) : Aff (sp t u) := by
  exact ⟨-6*aa t*(uu u)^2*t*(t+1),6*aa t*(uu u)^2*(t-1)^2,
    fun x=>by simp only [sp,pc];grind⟩
private theorem modelH (t u : K) : Quad (sH t u) := by
  let a:=t^2+t; let b:=3*t^2-14*t+3
  exact ⟨2*bb t*u*a,(-2)*bb t*(a-u*b),(-2)*bb t*b,
    fun x=>by simp only [a,b,sH,gap,hcore];grind⟩
private theorem modelL (t u : K) : Quad (sL t u) := by
  let a:=t^3-t^2-t+1; let b:=2*t^2-12*t+2
  exact ⟨(-6)*uu u*u*a,6*uu u*(a-u*b),6*uu u*b,
    fun x=>by simp only [a,b,sL,gap,lc];grind⟩

/-- The scalar/head samples used below are `K(1)=-2 JS(1)`,
`g K(t)=-JS(t)`, K(u)=0; and at 1,t,u, respectively,
`H=2C, gH=C, H=0` and `L=2Jp, gL=Jp, L=0`.
These are *samples*, not the unknown fourth-row interpolation
and not a determinant or paid outcome asserted at arbitrary x. -/
structure Samples (t u g half p0 p1 : K) (k h l : K→K) : Prop where
  kAff : Aff k
  hQuad : Quad h
  lQuad : Quad l
  k1 : 3*k 1=1-3*t
  kt : 6*g*k t=t^2*(t-3)
  ku : k u=0
  p1at : 2*(p0+p1*1)=1-u
  pt : p0+p1*t=(t-u)*g
  h1 : 6*h 1=1^2*cc t 1
  ht : 12*g*h t=t^2*cc t t
  hu : h u=0
  l1 : l 1=2*(p0*1+half*p1*1^2)
  lt : g*l t=p0*t+half*p1*t^2
  lu : l u=0

/-- All four polynomials, and p's true primitive, are forced by the
first three chronological samples. No fourth-stage coefficient is used
in identifying the entries in ScaledPrefix. -/
theorem calibrated (t u g half p0 p1 : K) (k h l : K→K)
    (hf:2*half=1) (two:(2:K)≠0) (three:(3:K)≠0)
    (dt:t-1≠0) (du:u-1≠0) (dtu:t-u≠0) (bt:bb t≠0) (gg:g≠0)
    (old:Samples t u g half p0 p1 k h l) :
    (∀ x,den t u*k x=sK t u x) ∧ (∀ x,den t u*(p0+p1*x)=sp t u x) ∧
    (∀ x,den t u*(p0*x+half*p1*x^2)=sJp t u x) ∧
    (∀ x,den t u*h x=sH t u x) ∧ (∀ x,den t u*l x=sL t u x) := by
  obtain ⟨ke,ge⟩:=primitive_forces_head t u g k du old.kAff old.k1 old.ku old.kt
  change 2*bb t*(t-u)*g=t^2*aa t*uu u at ge
  have kf (x : K):den t u*k x=sK t u x:=calc
    _=4*aa t*bb t*(3*(u-1)*k x) := by simp only [den,uu];grind
    _=_ := by rw [ke x]; simp only [sK,gap,bb];grind
  have pf : ∀x, den t u*(p0+p1*x)=sp t u x := by
    apply affine_two _ _ t dt (affScale _ ⟨p0,p1,fun _=>rfl⟩) (modelP t u)
    · apply ceq two
      calc
        _=den t u*(2*(p0+p1*1)) := by grind
        _=_ := by rw [old.p1at];simp only [den,sp,pc,aa,bb,uu];grind
    · change den t u*(p0+p1*t)=_
      rw [old.pt]
      calc
        _=6*aa t*uu u*(2*bb t*(t-u)*g) := by simp only [den];grind
        _=_ := by rw [ge];simp only [sp,pc,aa];grind
  let pconst:=(-6)*aa t*(uu u)^2*t*(t+1)
  let plin:=6*aa t*(uu u)^2*(t-1)^2
  have cp:den t u*p0=pconst:=by
    have e:=pf 0; simp only [sp,pc] at e; dsimp [pconst]; grind
  have lp:den t u*p1=plin:=by
    calc
      _=den t u*(p0+p1*1)-den t u*p0 := by grind
      _=_ := by rw [pf 1,cp];simp only [sp,pc,pconst,plin];grind
  have jp (x : K):den t u*(p0*x+half*p1*x^2)=sJp t u x:=by
    calc
      _=(den t u*p0)*x+half*(den t u*p1)*x^2 := by grind
      _=pconst*x+half*plin*x^2 := by rw [cp,lp]
      _=pconst*x+(2*half)*(3*aa t*(uu u)^2*(t-1)^2*x^2) := by dsimp [plin];grind
      _=_ := by rw [hf];simp only [pconst,sJp,jpc];grind
  have six:(6:K)≠0:=by
    have q:=prodnz two three;intro e;apply q;grind
  have twelve:(12:K)≠0:=by
    have q:=prodnz two six;intro e;apply q;grind
  have he : ∀ x, den t u*h x=sH t u x := by
    apply quadratic_three _ _ t u dt du dtu (quadScale _ old.hQuad) (modelH t u)
    · apply ceq six
      calc
        _=den t u*(6*h 1):=by grind
        _=_:=by rw [old.h1];simp only [den,sH,aa,bb,uu,gap,hcore,cc];grind
    · apply ceq (prodnz twelve gg)
      calc
        _=den t u*(12*g*h t):=by grind
        _=12*(aa t*bb t*uu u*t^2*cc t t):=by rw [old.ht];simp only [den];grind
        _=12*(-(t^2*aa t*uu u)*hcore t t):=by simp only [bb,hcore,cc];grind
        _=12*(-(2*bb t*(t-u)*g)*hcore t t):=by rw [ge]
        _=_:=by simp only [sH,gap];grind
    · change den t u*h u=_;rw [old.hu];simp only [sH,gap];grind
  have le : ∀ x, den t u*l x=sL t u x := by
    apply quadratic_three _ _ t u dt du dtu (quadScale _ old.lQuad) (modelL t u)
    · change den t u*l 1=_;rw [old.l1]
      calc
        _=2*(den t u*(p0*1+half*p1*1^2)):=by grind
        _=_:=by rw [jp]; simp only [sJp,sL,aa,uu,gap,jpc,lc];grind
    · apply ceq (prodnz (prodnz two bt) gg)
      calc
        _=2*bb t*den t u*(g*l t) := by grind
        _=2*bb t*(den t u*(p0*t+half*p1*t^2)) := by rw [old.lt];grind
        _=2*bb t*sJp t u t := by rw [jp]
        _=6*uu u*lc t t*(t^2*aa t*uu u) := by simp only [sJp,bb,jpc,lc];grind
        _=6*uu u*lc t t*(2*bb t*(t-u)*g) := by rw [ge]
        _=_ := by simp only [sL,gap];grind
    · change den t u*l u=_;rw [old.lu];simp only [sL,gap];grind
  exact ⟨kf,pf,jp,he,le⟩

variable {s : Nat}

def powers (v y : Vec K s) (k : Nat) : Vec K s := fun i=>v i*(y i)^k
def fHull (y v : Vec K s) (t : K) : Vec K s := fun i=>v i*sh t (y i)
def fMix (y v h : Vec K s) (u p0 p1 : K) : Vec K s :=
  fun i=>h i*(y i-u)-v i*(p0+p1*y i)
def jp (half p0 p1 x : K):=p0*x+half*p1*x^2

structure LowSix (N : Mat K s) (y v h : Vec K s) (half : K) (T2 T3 U0 U1 : K→K) : Prop where
  s0 : ∀ i, mv N v i=v i*y i
  s1 : ∀ i, mv N (powers v y 1) i=half*v i*(y i)^2+h i
  s2 : ∀ i, 3*mv N (powers v y 2) i=v i*(y i)^3+3*h i*T2 (y i)
  s3 : ∀ i, 4*mv N (powers v y 3) i=v i*(y i)^4+4*h i*T3 (y i)
  h0 : ∀ i, mv N h i=h i*U0 (y i)
  h1 : ∀ i, mv N (powers h y 1) i=h i*U1 (y i)
  t2Aff : Aff T2
  t3Quad : Quad T3
  u0Aff : Aff U0
  u1Quad : Quad U1

def kfun (t : K) (T2 : K→K) (x : K) := T2 x-(t+1)
def hfun (t : K) (T2 T3 : K→K) (x : K) := T3 x-(t+1)*T2 x+t-x*kfun t T2 x
def lfun (u p1 : K) (U0 U1 : K→K) (x : K) := U1 x-u*U0 x-p1

private theorem degrees (t u p1 : K) (T2 T3 U0 U1 : K→K) (a:Aff T2) (b:Quad T3)
    (c:Aff U0) (d:Quad U1) :
    Aff (kfun t T2) ∧ Quad (hfun t T2 T3) ∧ Quad (lfun u p1 U0 U1) := by
  obtain ⟨s0,s1,hs⟩:=a;obtain ⟨v0,v1,v2,hv⟩:=b
  obtain ⟨w0,w1,hw⟩:=c;obtain ⟨z0,z1,z2,hz⟩:=d
  refine ⟨⟨s0-(t+1),s1,fun x=>?_⟩,⟨v0-(t+1)*s0+t,v1-(t+1)*s1-s0+(t+1),v2-s1,fun x=>?_⟩,
      ⟨z0-u*w0-p1,z1-u*w1,z2,fun x=>?_⟩⟩
  · simp only [kfun,hs];grind
  · simp only [hfun,kfun,hs,hv];grind
  · simp only [lfun,hw,hz];grind

private theorem mv_four (N : Mat K s) (F G H J : Vec K s) (a b c d : K) (i : Fin s) :
    mv N (fun j=>a*F j+b*G j+c*H j+d*J j) i=
      a*mv N F i+b*mv N G i+c*mv N H i+d*mv N J i := by
  unfold mv dot; induction List.finRange s with
  | nil => simp only [sum];grind
  | cons j L ih => simp only [sum,ih];grind

structure ThreePhysical (N : Mat K s) (y v h : Vec K s) (t u half p0 p1 : K) (k H l : K→K) : Prop where
  f : ∀ i, 6*mv N (fHull y v t) i=v i*y i*jsc t (y i)+6*h i*k (y i)
  yf: ∀ i, 12*mv N (prodv y (fHull y v t)) i=
    v i*(2*(y i)^2*jsc t (y i)-(y i)^2*cc t (y i))+12*h i*(H (y i)+y i*k (y i))
  m : ∀ i, mv N (fMix y v h u p0 p1) i= -v i*jp half p0 p1 (y i)+h i*l (y i)

/-- The three complete low-prefix reads including their degree-refunds
really are consequences of the first FOUR scalar and first TWO head reads. -/
theorem three_paid (N : Mat K s) (y v h : Vec K s) (t u half p0 p1 : K)
    (T2 T3 U0 U1 : K→K) (hf:2*half=1) (p:LowSix N y v h half T2 T3 U0 U1) :
    ThreePhysical N y v h t u half p0 p1 (kfun t T2) (hfun t T2 T3) (lfun u p1 U0 U1) := by
  have F:fHull y v t=fun i=>1*powers v y 2 i+(-(t+1))*powers v y 1 i+t*v i+0*h i:=by
    funext i;simp only [fHull,sh,powers];grind
  have G:prodv y (fHull y v t)=fun i=>1*powers v y 3 i+(-(t+1))*powers v y 2 i+t*powers v y 1 i+0*h i:=by
    funext i;simp only [prodv,fHull,sh,powers];grind
  have J:fMix y v h u p0 p1=fun i=>1*powers h y 1 i+(-u)*h i+(-p0)*v i+(-p1)*powers v y 1 i:=by
    funext i;simp only [fMix,powers];grind
  constructor
  · intro i;rw [F,mv_four,p.s0 i,p.s1 i]
    calc
      _=2*(3*mv N (powers v y 2) i)-3*(t+1)*(2*half)*(v i*(y i)^2)-6*(t+1)*h i+6*t*v i*y i := by grind
      _=_ := by rw [p.s2 i,hf]; simp only [jsc,kfun];grind
  · intro i;rw [G,mv_four,p.s1 i]
    calc
      _=3*(4*mv N (powers v y 3) i)-4*(t+1)*(3*mv N (powers v y 2) i)+
          6*t*(2*half)*v i*(y i)^2+12*t*h i:=by grind
      _=_:=by rw [p.s2 i,p.s3 i,hf];simp only [jsc,cc,hfun,kfun];grind
  · intro i;rw [J,mv_four,p.h1 i,p.h0 i,p.s0 i,p.s1 i];simp only [lfun,jp];grind

/-- Inessential lines anywhere prior to a prospective fourth scalar:
all physical data at 1 and t have their original slope, data at u are
head-only, and other pairs are zero. This does not constrain any output
weight in a subsequent row. -/
def RetainedBefore (y v h : Vec K s) (q : Fin s) (t u g half : K) :=
  ∀ i, i.val<q.val →
     (y i=1 ∧ h i=v i*half) ∨ (y i=t ∧ h i=v i*g) ∨
     (y i=u ∧ v i=0) ∨ (v i=0 ∧ h i=0)

private theorem prefix_nulls (y v h : Vec K s) (q : Fin s) (t u g half p0 p1 : K)
    (p1a:p0+p1*1=(1-u)*half) (pta:p0+p1*t=(t-u)*g)
    (keep:RetainedBefore y v h q t u g half) :
    NullBefore q (fHull y v t) ∧ NullBefore q (prodv y (fHull y v t)) ∧
    NullBefore q (fMix y v h u p0 p1) := by
  have z:NullBefore q (fHull y v t) := by
    intro i e;rcases keep i e with ⟨b,_⟩|⟨b,_⟩|⟨_,b⟩|⟨b,_⟩ <;> simp only [fHull,sh,b] <;> grind
  refine ⟨z,fun i e=>by simp only [prodv,z i e];grind,?_⟩
  intro i e;rcases keep i e with ⟨b,c⟩|⟨b,c⟩|⟨b,c⟩|⟨b,c⟩
  · simp only [fMix,b,c,p1a];grind
  · simp only [fMix,b,c,pta];grind
  · simp only [fMix,b,c];grind
  · simp only [fMix,b,c];grind

structure FirstThree (y v h : Vec K s) (i j r q : Fin s) (t u g half : K) : Prop where
  ij : i.val<j.val
  jr : j.val<r.val
  rq : r.val<q.val
  yi : y i=1
  yj : y j=t
  yr : y r=u
  vi : v i≠0
  vj : v j≠0
  vr : v r=0
  hi : h i=v i*half
  hj : h j=v j*g
  hr : h r≠0
  keep : RetainedBefore y v h q t u g half

/-- At any retained old row the three true lower-triangular reads are
zero on the left. This is where chronological, not sorted numeric, order
enters the interpolation argument. -/
private theorem zero_samples (N : Mat K s) (y v h : Vec K s) (q : Fin s) (t u half p0 p1 : K)
    (k H l : K→K) (hn:Lower N) (paid:ThreePhysical N y v h t u half p0 p1 k H l)
    (nf:NullBefore q (fHull y v t)) (ng:NullBefore q (prodv y (fHull y v t)))
    (nm:NullBefore q (fMix y v h u p0 p1)) (i : Fin s) (prior:i.val<q.val) :
    6*h i*k (y i)= -v i*y i*jsc t (y i) ∧
    12*h i*H (y i)=v i*(y i)^2*cc t (y i) ∧
    h i*l (y i)=v i*jp half p0 p1 (y i) := by
  have van (F : Vec K s) (hp:NullBefore q F) : mv N F i=0 := by
    rw [mv_local N i F hn (fun j prev=>hp j (by omega)),hp i prior];grind
  have ef:=paid.f i;have eg:=paid.yf i;have em:=paid.m i
  rw [van _ nf] at ef; rw [van _ ng] at eg;rw [van _ nm] at em
  refine ⟨by grind,?_,by grind⟩
  calc
    _=(v i*(2*(y i)^2*jsc t (y i)-(y i)^2*cc t (y i))+12*h i*(H (y i)+y i*k (y i)))-
      2*y i*(v i*y i*jsc t (y i)+6*h i*k (y i))+v i*(y i)^2*cc t (y i) := by grind
    _=_ := by rw [←ef,←eg];grind

theorem true_samples (N : Mat K s) (y v h : Vec K s) (i j r q : Fin s) (t u g half p0 p1 : K)
    (k H l : K→K) (hn:Lower N) (two:(2:K)≠0) (three:(3:K)≠0) (hf:2*half=1)
    (low:FirstThree y v h i j r q t u g half)
    (p1a:p0+p1*1=(1-u)*half) (pta:p0+p1*t=(t-u)*g)
    (ka:Aff k) (hq:Quad H) (lq:Quad l)
    (pay:ThreePhysical N y v h t u half p0 p1 k H l) : Samples t u g half p0 p1 k H l := by
  obtain ⟨nf,ng,nm⟩:=prefix_nulls y v h q t u g half p0 p1 p1a pta low.keep
  have si:=zero_samples N y v h q t u half p0 p1 k H l hn pay nf ng nm i
    (by have:=low.ij;have:=low.jr;have:=low.rq;omega)
  have sj:=zero_samples N y v h q t u half p0 p1 k H l hn pay nf ng nm j
    (by have:=low.jr;have:=low.rq;omega)
  have sr:=zero_samples N y v h q t u half p0 p1 k H l hn pay nf ng nm r low.rq
  rw [low.yi,low.hi] at si;rw [low.yj,low.hj] at sj;rw [low.yr,low.vr] at sr
  have six:(6:K)≠0:=by have e:=prodnz two three;intro hz;apply e;grind
  have twelve:(12:K)≠0:=by have e:=prodnz two six;intro hz;apply e;grind
  refine ⟨ka,hq,lq,?_,?_,?_,?_,pta,?_,?_,?_,?_,?_,?_⟩
  · apply ceq low.vi
    calc
      _=(6*(v i*half)*k 1) := by calc _=v i*(3*k 1)*(2*half):=by rw [hf];grind
                                       _=_:=by grind
      _=_ := by rw [si.1];simp only [jsc];grind
  · apply ceq low.vj
    calc _=6*(v j*g)*k t := by grind
         _=_:=by rw [sj.1];simp only [jsc];grind
  · apply cancel (prodnz six low.hr); have e:=sr.1;grind
  · rw [p1a];calc _=(1-u)*(2*half):=by grind
                  _=_:=by rw [hf];grind
  · apply ceq low.vi
    calc _=12*(v i*half)*H 1:=by calc _=v i*(6*H 1)*(2*half):=by rw [hf];grind
                                      _=_:=by grind
         _=_:=by rw [si.2.1];grind
  · apply ceq low.vj;calc _=12*(v j*g)*H t:=by grind
                          _=_:=by rw [sj.2.1];grind
  · apply cancel (prodnz twelve low.hr);have e:=sr.2.1;grind
  · apply ceq low.vi
    calc _=2*((v i*half)*l 1):=by calc _=v i*l 1*(2*half):=by rw [hf];grind
                                       _=_:=by grind
         _=_:=by rw [si.2.2];simp only [jp];grind
  · apply ceq low.vj;calc _=(v j*g)*l t:=by grind
                          _=_:=by rw [sj.2.2];rfl
  · apply cancel low.hr;have e:=sr.2.2;grind

private theorem choose_p (t u g half : K) (dt:t-1≠0) :
    ∃ p0 p1, p0+p1*1=(1-u)*half ∧ p0+p1*t=(t-u)*g := by
  let s0:=(1-u)*half; let st:=(t-u)*g
  let p1:=(st-s0)*(t-1)⁻¹
  refine ⟨s0-p1,p1,by dsimp [s0];grind,?_⟩
  have inv:=Lean.Grind.Field.mul_inv_cancel dt
  calc
    _=s0+(st-s0)*((t-1)*(t-1)⁻¹) := by dsimp [p1];grind
    _=_ := by rw [inv];dsimp [st];grind

/-- Degenerate first vertical pivots t=0, t=3, 3t=1 are independently
excluded using just the genuine unscaled chronological head formula. -/
theorem degenerate_entrances (t u g : K) (two:(2:K)≠0) (g0:g≠0)
    (dt:t-u≠0) (du:u-1≠0) (e:2*bb t*(t-u)*g=t^2*aa t*uu u) :
    t≠0 ∧ aa t≠0 ∧ bb t≠0 := by
  have one:(0:K)≠1:=Lean.Grind.Field.zero_ne_one
  have t0:t≠0:=by
    intro z;rw [z] at e dt
    have b:bb (0:K)≠0:=by intro hz;simp only [bb] at hz;grind
    have ne:=prodnz (prodnz (prodnz two b) dt) g0
    apply ne;rw [e];grind
  have a0:aa t≠0:=by
    intro az
    have t3:t=3:=by unfold aa at az;grind
    have eight:(8:K)≠0:=by have en:=prodnz (prodnz two two) two;intro z;apply en;grind
    have bt:bb t≠0:=by intro z;apply eight;rw [t3] at z;simp only [bb] at z;grind
    have ne:=prodnz (prodnz (prodnz two bt) dt) g0
    apply ne;rw [e,az];grind
  have b0:bb t≠0:=by
    intro bz;rw [bz] at e
    have tsq:t^2≠0:=by have ne:=prodnz t0 t0;intro z;apply ne;grind
    have un:uu u≠0:=du
    have ne:=prodnz (prodnz tsq a0) un
    apply ne;grind
  exact ⟨t0,a0,b0⟩

/-- The very next regular physical row need not be normalized in N:
choose its actual head/scalar ratio G. The previous independent rows
and any staggered zero/proportional copies all contribute zero to these
three features; the *same* physical diagonal pays all three equations. -/
theorem next_raw (N : Mat K s) (y v h : Vec K s) (q : Fin s) (t u g G half p0 p1 : K)
    (k H l : K→K) (hn:Lower N) (pay:ThreePhysical N y v h t u half p0 p1 k H l)
    (keep:RetainedBefore y v h q t u g half)
    (p1a:p0+p1*1=(1-u)*half) (pta:p0+p1*t=(t-u)*g)
    (live:v q≠0) (ratio:h q=v q*G) :
    6*(N q q*sh t (y q))=y q*jsc t (y q)+6*G*k (y q) ∧
    12*G*H (y q)=(y q)^2*cc t (y q) ∧
    N q q*(G*(y q-u)-(p0+p1*y q))=G*l (y q)-jp half p0 p1 (y q) := by
  obtain ⟨nf,ng,nm⟩:=prefix_nulls y v h q t u g half p0 p1 p1a pta keep
  have ef:=pay.f q; have ey:=pay.yf q;have em:=pay.m q
  rw [mv_local N q _ hn nf,ratio] at ef
  rw [mv_local N q _ hn ng,ratio] at ey
  rw [mv_local N q _ hn nm,ratio] at em
  simp only [fHull] at ef; simp only [prodv,fHull] at ey; simp only [fMix,ratio] at em
  have h0 : 6*(N q q*sh t (y q))=y q*jsc t (y q)+6*G*k (y q) := by
    apply ceq live
    calc _=6*(N q q*(v q*sh t (y q))) := by grind
         _=_ := by rw [ef];grind
  have hy : 12*(N q q*(y q*sh t (y q)))=
      2*(y q)^2*jsc t (y q)-(y q)^2*cc t (y q)+12*G*(H (y q)+y q*k (y q)):=by
    apply ceq live
    calc _=12*(N q q*(y q*(v q*sh t (y q)))) := by grind
         _=_ := by rw [ey];grind
  refine ⟨h0,?_,?_⟩
  · calc _=(2*(y q)^2*jsc t (y q)-(y q)^2*cc t (y q)+12*G*(H (y q)+y q*k (y q)))-
               2*y q*(y q*jsc t (y q)+6*G*k (y q))+(y q)^2*cc t (y q) := by grind
         _=_ := by rw [←hy,←h0];grind
  · apply ceq live
    calc _=N q q*(v q*G*(y q-u)-v q*(p0+p1*y q)) := by grind
         _=_ := by rw [em];grind

/-- Fully physical parameter-specific fourth-clock theorem, with NO
postulated interpolation samples or cleared parameter tables. The only
global data are the four scalar/two signed-head low reads. -/
theorem true_fourth_from_six (N : Mat K s) (y v h : Vec K s) (i j r q : Fin s)
    (t u g half : K) (T2 T3 U0 U1 : K→K)
    (hn:Lower N) (two:(2:K)≠0) (three:(3:K)≠0) (hf:2*half=1)
    (low:FirstThree y v h i j r q t u g half) (pay:LowSix N y v h half T2 T3 U0 U1)
    (dt:t-1≠0) (du:u-1≠0) (dtu:t-u≠0) (gg:g≠0) (live:v q≠0)
    (nz:y q≠0) (x1:y q≠1) (xt:y q≠t) (xu:y q≠u) : theta t (y q)=0 := by
  obtain ⟨p0,p1,p1a,pta⟩:=choose_p t u g half dt
  let k:=kfun t T2
  let H:=hfun t T2 T3
  let l:=lfun u p1 U0 U1
  have P:=three_paid N y v h t u half p0 p1 T2 T3 U0 U1 hf pay
  obtain ⟨kf,hq,lq⟩:=degrees t u p1 T2 T3 U0 U1 pay.t2Aff pay.t3Quad pay.u0Aff pay.u1Quad
  have samples:=true_samples N y v h i j r q t u g half p0 p1 k H l hn two three hf low p1a pta kf hq lq P
  obtain ⟨_,head⟩:=primitive_forces_head t u g k du kf samples.k1 samples.ku samples.kt
  obtain ⟨_,at3,bt⟩:=degenerate_entrances t u g two gg dtu du head
  obtain ⟨K0,pp,jpc,H0,L0⟩:=calibrated t u g half p0 p1 k H l hf two three dt du dtu bt gg samples
  let x:=y q;let G:=h q*(v q)⁻¹;let e:=N q q
  have ratio:h q=v q*G:=calc
    _=h q*(v q*(v q)⁻¹):=by rw [Lean.Grind.Field.mul_inv_cancel live];grind
    _=_:=by dsimp [G];grind
  obtain ⟨eq0,eq1,eq2⟩:=next_raw N y v h q t u g G half p0 p1 k H l hn P low.keep p1a pta live ratio
  have six:(6:K)≠0:=by have e:=prodnz two three;intro z;apply e;grind
  have twelve:(12:K)≠0:=by have e:=prodnz two six;intro z;apply e;grind
  have ch:(432:K)≠0:=by
    have e:=prodnz (prodnz (prodnz twelve twelve) three) (show (1:K)≠0 from fun z=>Lean.Grind.Field.zero_ne_one z.symm)
    intro z;apply e;grind
  let JS:=(6:K)⁻¹*(x*jsc t x)
  let C:=(12:K)⁻¹*(x^2*cc t x)
  have js6:6*JS=x*jsc t x:=calc
    _=((6:K)*(6:K)⁻¹)*(x*jsc t x):=by dsimp [JS];grind
    _=_:=by rw [Lean.Grind.Field.mul_inv_cancel six];grind
  have c12:12*C=x^2*cc t x:=calc
    _=((12:K)*(12:K)⁻¹)*(x^2*cc t x):=by dsimp [C];grind
    _=_:=by rw [Lean.Grind.Field.mul_inv_cancel twelve];grind
  have table:ScaledPrefix t u x JS (H x) C (k x) (p0+p1*x) (sh t x) (l x) (jp half p0 p1 x) := by
    refine ⟨?_,H0 x,?_,K0 x,pp x,rfl,L0 x,jpc x⟩
    · calc _=2*aa t*bb t*uu u*(6*JS):=by simp only [den];grind
           _=_:=by rw [js6];simp only [sJS];grind
    · calc _=aa t*bb t*uu u*(12*C):=by simp only [den];grind
           _=_:=by rw [c12];simp only [sC];grind
  apply proper_fourth_forced t u x e G _ JS _ _ C _ _ _ table ?_ ?_ eq2 ch at3 bt du nz xt x1 xu
  · apply ceq six
    change 6*(N q q*sh t (y q))=6*(JS+G*k x)
    rw [eq0];change x*jsc t x+6*G*k x=6*(JS+G*k x);rw [←js6];grind
  · apply ceq twelve
    calc _=12*G*H (y q) := by dsimp [x];grind
         _=_:=by rw [eq1,c12]

#print axioms primitive_forces_head
#print axioms calibrated
#print axioms three_paid
#print axioms true_samples
#print axioms degenerate_entrances
#print axioms true_fourth_from_six
end RKCert.DIRK13VerticalPrefix
