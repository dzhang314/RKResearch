#!/usr/bin/env python3
import sympy as S, flint as F
t,r,x=S.symbols("t r x");p=2*t
BJ=S.Matrix(5,5,lambda i,j:S.factorial(i+1)*S.factorial(j+1)/S.factorial(i+j+4))
d=S.Matrix([[j*p**(j-1)-(r if j==1 else 0)for j in range(1,6)]])*BJ.inv()
psi0=S.expand(sum(d))
# Scaled normalized moments t^2 int psi(X)(X/t)^j dX:
mom=[S.expand(t**(2-j)*(d*S.Matrix([S.factorial(j)*S.factorial(i+1)/S.factorial(i+j+2)for i in range(5)]))[0])for j in range(2)]
mom += [2*(1-r)] +[j*(j-1)*2**(j-2)for j in range(3,7)]
C=F.fmpz_mpoly_ctx.get(["t","r"]);tt,rr=C.gens()
def from_expr(e,prim=False):
    n=S.Poly(e,t,r).clear_denoms()[1]
    if prim:n=n.primitive()[1]
    return C.from_dict({key:int(v)for key,v in n.terms()})
def exact_poly(e):
    n=S.Poly(e,t,r)
    assert all(v.is_Integer for key,v in n.terms()),n
    return C.from_dict({key:int(v)for key,v in n.terms()})
def fp(a):
    return F.fmpz_poly([a.to_dict().get((i,0),0)for i in range(a.degrees()[0]+1)])
def JJ(x):return 132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
co=21120*t**5-21120*t**4+7200*t**3-960*t**2-40*t*r+40*t
B=co-r*r+5*r
Rx=S.Poly(r*r*x*x*(2-x)+(x-1)*(B*(x*x-2*x)-4*r+2*r*(1-r)*x),x)
H0=S.Poly((x-2)*Rx,x)
h=[]
for j in range(3):
    val=S.expand(sum(H0.nth(i)*mom[i+j]for i in range(5))+(2*t*t*Rx.eval(0)*psi0/42 if j==0 else 0))
    h.append(exact_poly(val))
base=tuple(h);h0,h1,h2=h
g=h0.gcd(h1).gcd(h2)
h0,h1,h2=(x//g for x in h)
assert g==4
assert tuple(o.degrees() for o in (h0,h1,h2))==((10,3),(5,2),(5,2))
E=h0*h2-h1*h1

def homog(poly,n,a,b):
    return sum(exact_poly(poly.nth(i))*a**i*b**(n-i)for i in range(n+1))
# H0*a^2*(a-2)*[4a-(1-r)a^2-4] = 32 r Rnum(a) on the original scaling.
Jgate=homog(S.Poly(16*JJ(t*x)-x**3*(3*x*x-15*x+20)*JJ(2*t),x),5,h1,h0)
Wgate=g*h1*h1*(h1-2*h0)*(4*h0*h1-(1-rr)*h1*h1-4*h0*h0)-32*rr*h0*homog(Rx,3,h1,h0)
assert E.degrees()==(15,5) and Wgate.degrees()==(40,14)
assert [e.degrees() for e,_ in Jgate.factor()[1]]==[(10,3),(40,12)]

E=E.factor()[1][0][0]
facJ=Jgate.factor()[1]
W=Wgate.factor()[1][0][0]
assert len(E.factor()[1])==1 and len(Wgate.factor()[1])==1
vals=[]
for nm,b0 in [(f"J{i}",h)for i,(h,k) in enumerate(facJ)]+[("W",W)]:
    a=fp(E.resultant(b0,"r"))
    print("projection",nm,a.degree(),flush=True)
    vals.append((nm,a))
assert [p.degree() for _,p in vals]==[50,200,230]
wanted={'J0':[(1,6),(4,1),(4,2),(19,1)],'J1':[(1,18),(4,8),(19,4),(59,1)]}
for nm,v in vals[:-1]:
    g=v.gcd(vals[-1][1])
    assert sorted((b.degree(),m)for b,m in g.factor()[1])==wanted[nm]
    assert [b for b,m in g.factor()[1]if b.degree()==1]==[F.fmpz_poly([0,1])]
    print("projected common",nm,wanted[nm],flush=True)

def am_guard():
 b0=exact_poly(B); c0=exact_poly(co);s0=2*c0+8*rr
 denY=2*h0-(1-rr)*h1;numY=4*h0-2*h1
 return [('rho',rr),('B',b0),('J2',exact_poly(JJ(2*t))),('h0',h0),('h1',h1),('a-2',h1-2*h0),('a-y',h1*denY-numY*h0),('denY',denY),('y-1',numY-denY),('a-harmonic',b0*h1*h1-s0*h0*h1-4*rr*h0*h0),('harmonic-1',b0-s0-4*rr),('harmonic-discrim',s0*s0+16*rr*b0)]
from functools import lru_cache
def field_gcd(Fac,Ps,guards):
 K=F.fmpq_poly(list(Fac));zero=F.fmpq_poly([])
 def red(a):return a%K
 @lru_cache(maxsize=512)
 def cached_inv(asstr):
    a=F.fmpq_poly(list(F.fmpq(v) for v in asstr))
    g,u,v=a.xgcd(K)
    assert g.degree()==0
    return red(u/g[0])
 def inv(a):return cached_inv(tuple(str(v)for v in a))
 def trim(a):
    while a and not a[-1]:a.pop()
    return a
 def rem(a,b):
    a=a[:];iv=inv(b[-1])
    while len(a)>=len(b):
        j=len(a)-len(b);c=red(a[-1]*iv)
        for i,q in enumerate(b):a[i+j]=red(a[i+j]-c*q)
        trim(a)
    return a
 def gcd(a,b):
    while b:a,b=b,rem(a,b)
    return [red(q*inv(a[-1]))for q in a]
 def lift(P):
    out=[zero]*(P.degrees()[1]+1)
    for(i,j),v in P.to_dict().items():out[j]=red(out[j]+F.fmpq_poly([0]*i+[v]))
    return trim(out)
 def divide(a,b):
    a=a[:];iv=inv(b[-1]);out=[zero]*(len(a)-len(b)+1)
    while len(a)>=len(b):
        j=len(a)-len(b);c=red(a[-1]*iv);out[j]=c
        for i,q in enumerate(b):a[i+j]=red(a[i+j]-c*q)
        trim(a)
    assert not a
    return trim(out)
 GCD=lift(Ps[0])
 for pp in Ps[1:]:GCD=gcd(GCD,lift(pp))
 d0=len(GCD)-1;details=[]
 for nam,g0 in guards:
    gp=lift(g0)
    while len(GCD)>1:
        g=gcd(GCD,gp)
        if len(g)==1:break
        GCD=divide(GCD,g)
        details.append((nam,len(g)-1))
 return d0,details,GCD
fg=[]
for (nm,v),(J0,_) in zip(vals[:-1],facJ):
    g=v.gcd(vals[-1][1])
    for Fac,k0 in g.factor()[1]:
        if Fac.degree() in (1,59):continue
        nf,details,rd=field_gcd(Fac,[E,J0,W],am_guard())
        assert len(rd)==1 and details and all(g0 in ["rho","h0"] for g0,_ in details)
        print("field",nm,Fac.degree(),"constant",Fac[0],"input rho degree",nf,"saturation",details,"output rho degree",len(rd)-1,flush=True)
        fg.append((nm,Fac,nf,details,rd))

def residue_stage(prime,t,z,s,a,y):
    ctx=F.fmpz_mod_poly_ctx(prime)
    X=ctx([0,1]);O=ctx([1]);Z0=ctx([])
    def inv(u):return pow(int(u)%prime,-1,prime)
    def val(A,x0):return int(A(x0)) if isinstance(A,type(X)) else A%prime
    def j0(X):return 132*(t*X)**5-330*(t*X)**4+300*(t*X)**3-120*(t*X)**2+20*t*X-1
    def f(X):return X*X*(2-X)
    def k(X):return X*X*(X-1)*(3*X-7)*inv(3)
    def gam(X):return -X**3*(3*X*X-15*X+20)*inv(12)
    S0=-3*j0(2)*inv(4)%prime
    R=f(X)-4*(X-1)*(X-z)*(X-s)*inv((2-z)*(2-s))
    def card(ns,a):
        pol=O
        for b in ns:
            if b!=a:pol*=(X-b)*inv(a-b)
        return pol
    def tap(ns,x,v,w):
        M=[(x*x-v)*inv(2),(x**3-v)*inv(3),(x**4+(x-2)*v)*inv(4),(x**5+(x*x+x-3)*v-w)*inv(5)]
        out=[]
        for a in ns:
            ca=card(ns,a)
            out.append(sum(int(ca[j])*M[j]for j in range(len(ns)))*inv(a)%prime)
        return out
    def actual(ns,x,v,w):
        us=tap(ns,x,v,w)
        M2=sum(d**2*e for d,e in zip(ns,us))
        M3=sum(d**3*e for d,e in zip(ns,us))
        raw2=(2*M2-M3-(1-x)*v)*inv(4)%prime
        checksum=(sum(d*f(d)*e for d,e in zip(ns,us))-8*raw2-w-(1-x)*v)%prime
        if checksum:raise ArithmeticError("old first marked cubic inconsistency")
        return (sum(d**5*e for d,e in zip(ns,us))%prime,(sum(d*d*f(d)*e for d,e in zip(ns,us))-16*raw2)%prime,(sum(k(d)*e for d,e in zip(ns,us))+4*raw2*inv(3))%prime)
    M0=[j0(1)%prime,-j0(2)*inv(4)%prime,(j0(z)-S0*k(z))*inv(f(z))%prime]
    MP=sum(card([1,2,z],a)*b for a,b in zip([1,2,z],M0))
    Wr=(j0(X)-R*MP)*inv(S0)
    Wa=gam(a)%prime;Vy=val(R,y);Wy=val(Wr,y)
    if val(Wr,s)!=k(s)%prime or (j0(a)-S0*Wa)%prime or (((3*y*y+3*y-14)*Vy+12*Wy)-12*gam(y))%prime:return "old marker mismatch"
    ns0=[1,2,z,s]
    try:
        ua=actual(ns0,a,0,Wa);uy=actual(ns0,y,Vy,Wy)
        u6=actual([1,2],z,f(z)%prime,k(z)%prime)
        u7=actual([1,2,z],s,f(s)%prime,k(s)%prime)
    except ArithmeticError: return "old actual moments fail"
    L0=(-1)+(X-2)*(((ua[0]-a**6*inv(6))*inv(Wa)+1)*inv(a-2)%prime)
    L1=3+(X-2)*((ua[1]*inv(Wa)-3)*inv(a-2)%prime)
    L2=(X-2)*(ua[2]*inv(Wa*(a-2))%prime)
    dat=[]
    for m,vec in [(z,u6),(s,u7)]:
        dat.append([((x0-(m**6*inv(6) if j==0 else 0)-val(L,m)*k(m))*inv(f(m)))%prime for j,(x0,L) in enumerate(zip(vec,[L0,L1,L2]))])
    P0,P1,P2=[sum(card(ns0,d)*v for d,v in zip(ns0,l0))for l0 in zip([-inv(6),0,0],[5*inv(3),-1,0],*dat)]
    err=[(q-(y**6*inv(6) if j==0 else 0)-val(L,y)*Wy-val(P,y)*Vy)%prime for j,(q,L,P)in enumerate(zip(uy,[L0,L1,L2],[P0,P1,P2]))]
    if any(err):return "old raw recipient exact sixth primitive mismatch",err
    # Stage10 if needed.
    ns=[*ns0,a,y]
    vv=[f(q)%prime for q in ns0]+[0,Vy]
    ww=[k(q)%prime for q in ns0]+[Wa,Wy]
    lead=[(d-2)*v%prime for d,v in zip(ns,vv)]
    M=F.fmpz_mod_mat([[d**i%prime for d in ns]for i in range(1,6)]+[lead],F.fmpz_mod_ctx(prime))
    if not M.det():return "bad matrix"
    iv=M.inv()
    out=[]
    for st,v,w,guards in [("raw",R,Wr,[1,2,z,s,y]),("clean",Z0,j0(X)*inv(S0),[2,a])]:
        mom=[(X*X-v)*inv(2),(X**3-v)*inv(3),(X**4+(X-2)*v)*inv(4),(X**5+(X*X+X-3)*v-w)*inv(5),X**6*inv(6)+P0*v+L0*w,w-(1-X)*v]
        Us=[sum(int(iv[i,j])*mom[j]for j in range(6))for i in range(6)]
        tap4=(sum(vi*e for vi,e in zip(vv,Us))-(1-X)*v)*inv(4)
        F1=sum(d*d*vi*e for d,vi,e in zip(ns,vv,Us))-16*tap4-P1*v-L1*w
        F2=sum(wi*e for wi,e in zip(ww,Us))+4*tap4*inv(3)-P2*v-L2*w
        g=O
        for a0 in guards:g*=X-a0
        Ap,ra=divmod(F1,g);Bp,rb=divmod(F2,g)
        if ra or rb:return "hypothetical old donors fail",st,ra,rb
        out.append((st,Ap.degree(),Bp.degree(),Ap.gcd(Bp).degree(),str(Ap),str(Bp)))
    return out



b0,c0=exact_poly(B),exact_poly(co)
def ev(P,p,t):
    ctx=F.fmpz_mod_poly_ctx(p)
    if P.is_zero():return ctx([])
    ds=P.to_dict()
    out=[0]*(P.degrees()[1]+1)
    for (i,j),q in ds.items():out[j]=(out[j]+int(q)*pow(t,i,p))%p
    return ctx(out)

# Verify the symmetric harmonic raw quadratic directly.
z=S.symbols("z");J0=JJ(t);J2=JJ(2*t);S0=-3*J2/4
f=x*x*(2-x);k=x*x*(x-1)*(3*x-7)/3
mleft=S.Poly(JJ(t*x)-S0*k-f*(J0*(2-x)-J2*(x-1)/4),x)
mright=S.Poly(f*(x-1)*(x-2),x)
nn,dd=4-2*z,2-(1-r)*z
def hh(P):return sum(P.nth(j)*nn**j*dd**(5-j)for j in range(6))
CZ=F.fmpz_mpoly_ctx.get(["t","r","z"])
def sz(expr):
    return CZ.from_dict({ks:int(v)for ks,v in S.Poly(expr,t,r,z).terms()})
L=S.Poly(mleft.eval(z)*hh(mright)-mright.eval(z)*hh(mleft),t,r,z).clear_denoms()[1].primitive()[1]
gg=sz((z-1)*r*((r+1)*z-2)*((r-1)*z**2+4*z-4)*z**2*(z-2)**2)
u,v=divmod(sz(L.as_expr()),gg)
BN=sz(B*z*z-(2*co+8*r)*z-4*r)
assert not v and (u==BN or u==-BN)
print("symmetric harmonic quadratic verified exactly",flush=True)

pr,tv,rv=19,7,14
ctx=F.fmpz_mod_poly_ctx(pr);X=ctx([0,1])
Fac=[b for b,m in vals[1][1].gcd(vals[-1][1]).factor()[1]if b.degree()==59][0]
assert Fac[0]==4446024
FT=ctx(list(Fac))
assert FT.degree()==59 and FT(tv)==0 and FT.derivative()(tv)!=0
GJ=facJ[1][0]
er,jr,wr=[ev(p,pr,tv)for p in [E,GJ,W]]
assert any(x.degree()==y.degrees()[1] for x,y in zip([er,jr,wr],[E,GJ,W]))
assert er.gcd(jr).gcd(wr)==X-rv
assert JJ(2*tv)%pr!=0 and tv%pr!=0
Bv=int(ev(b0,pr,tv)(rv));cv=int(ev(c0,pr,tv)(rv))
h0v=int(ev(h0,pr,tv)(rv));h1v=int(ev(h1,pr,tv)(rv))
assert rv % pr and Bv % pr
a=h1v*pow(h0v,-1,pr)%pr
y=(4-2*a)*pow((2-(1-rv)*a)%pr,-1,pr)%pr
assert (a,y)==(11,8)
hh=Bv*X**2-(2*cv+8*rv)*X-4*rv
zr=[15,18]
assert hh.degree()==2 and all(hh(z)==0 and hh.derivative()(z)!=0 for z in zr)
assert len({0,1,2,a,y,*zr})==7
assert a**3*(3*a*a-15*a+20)%pr!=0
print("good place: 19; t=7 rho=14; rho input degrees",er.degree(),jr.degree(),wr.degree(),"; clean 11, raw 8, harmonics 15/18",flush=True)
target=[('raw',1,1,0,'7*x + 17','11*x + 12'),('clean',4,4,0,'16*x^4 + 18*x + 17','15*x^4 + 7*x^3 + 9*x^2 + 12*x + 18')]
for z,s in [zr,zr[::-1]]:
    out=residue_stage(pr,tv,z,s,a,y)
    assert out==target,(z,s,out)
    print("harmonic assignment",z,s,"full capped residuals",out,flush=True)
