#!/usr/bin/env python3
import flint as F,sys,time
R=F.fmpz_mpoly_ctx.get(["r","B","x","D"]);zero=R.constant(0);one=R.constant(1)
class Q:
 def __init__(self,n,d=1):
    if isinstance(n,Q):
        assert d==1
        self.n,self.d=n.n,n.d;return
    if isinstance(n,int):n=R.constant(n)
    if isinstance(d,int):d=R.constant(d)
    assert d
    if d!=one and n:
        c=n.gcd(d);n//=c;d//=c
    if not n:d=one
    if d.leading_coefficient()<0:n=-n;d=-d
    self.n,self.d=n,d
 def __repr__(self):
    return str(self.n) if self.d==one else "(%s)/(%s)"%(self.n,self.d)
 def __bool__(self):return bool(self.n)
 def __add__(self,other):
    if isinstance(other,H):return other+self
    o=Q(other);return Q(self.n*o.d+o.n*self.d,self.d*o.d)
 __radd__=__add__
 def __neg__(self):return Q(-self.n,self.d)
 def __sub__(self,o):return self+(-o)
 def __rsub__(self,o):return -self+o
 def __mul__(self,other):
    if isinstance(other,H):return other*self
    o=Q(other);return Q(self.n*o.n,self.d*o.d)
 __rmul__=__mul__
 def __truediv__(self,other):
    o=Q(other);return Q(self.n*o.d,self.d*o.n)
 def __rtruediv__(self,other):return Q(other)/self
 def __pow__(self,n):
    return Q(self.n**n,self.d**n) if n>=0 else Q(self.d**(-n),self.n**(-n))
class H:
 def __init__(self,a,b=0):self.a,self.b=Q(a),Q(b)
 def __add__(self,other):
    if isinstance(other,H):return H(self.a+other.a,self.b+other.b)
    return H(self.a+other,self.b)
 __radd__=__add__
 def __neg__(self):return H(-self.a,-self.b)
 def __sub__(self,o):return self+(-o)
 def __rsub__(self,o):return -self+o
 def __mul__(self,other):
    if isinstance(other,H):
      return H(self.a*other.a-mn*self.b*other.b,self.a*other.b+self.b*other.a+ms*self.b*other.b)
    return H(self.a*other,self.b*other)
 __rmul__=__mul__
 def __truediv__(self,other):
    if not isinstance(other,H):return H(self.a/other,self.b/other)
    q0,q1=other.a,other.b
    n=q0*q0+ms*q0*q1+mn*q1*q1
    return self*H((q0+ms*q1)/n,-q1/n)
 def __rtruediv__(self,other):return H(other)/self
 def __pow__(self,n):
    if n<0:return self.__rtruediv__(1)**(-n)
    y=H(1)
    for _ in range(n):y=y*self
    return y
 def ev(self):return self.a+self.b*x
r,B,x,D=map(Q,R.gens());mn=-4*r/B;ms=2+(1-r)*mn/2
def f(u):return u*u*(2-u)
def k(u):return u*u*(u-1)*(3*u-7)/3
def h2(u):return u*u-ms*u+mn
def h4(u):return (u-1)*(u-2)*h2(u)
vR=f(x)+B/r**2*(x-1)*h2(x)
gc=-x**3*(3*x*x-15*x+20)/12; dd=(3*x*x+3*x-14)/12
U=H(0,1)
old1=U*U*(U-1)/3;old2=old1/4
p4=(old1-(1-U)*f(U))/4
harm0=old1+32*old2-U**6/6
harm1=harm0+old1-16*p4
harm2=(-old2+p4)*4/3
# These are true pure outputs at both harmonic donors, before subtracting affine L*W.
Ps=[]
for base,one0,two0,eta in zip([harm0,harm1,harm2],[-Q(1,6),-Q(1,6),0],[Q(5,3),Q(2,3),0],[-1,2,0]):
    at=one0+(two0-one0)*(U-1)
    cp=(base/f(U)-at)/((U-1)*(U-2))
    Ap=(k(U)/f(U))/((U-1)*(U-2))
    val=one0+(two0-one0)*(x-1)+(x-1)*(x-2)*cp.ev()
    ca=(x-1)*((x-U)*Ap).ev()*eta
    cb=(x-1)*((U-2)*Ap).ev()
    Ps.append((val-ca,cb))
def moments(v,w,tap,vd,wd):
    M1=(x*x-v)/2;M2=(x**3-v)/3;M3=(x**4+(x-2)*v)/4;M4=(x**5+(x*x+x-3)*v-w)/5
    M5=(ms+3)*M4-(mn+3*ms+2)*M3+(3*mn+2*ms)*M2-2*mn*M1+tap*x*h4(x)
    s4=(2*M2-M3-(1-x)*v+tap*(vd-f(x)))/4
    comb=2*M4-16*s4+tap*x*x*(vd-f(x))
    AW=M4-10*M3/3+7*M2/3+4*s4/3+tap*(wd-k(x))
    return M5-x**6/6,comb-x**6/6,AW
def fac_fmt(a):
    u,k=a.n.factor()
    return (u,[(f0.degrees(),e,len(f0.to_dict()),str(f0)if len(f0.to_dict())<12 else None)for f0,e in k])
allG={}
for rf in [True,False]:
    if rf:
        wc=gc+vR*D;wr=gc-dd*vR;th=4*vR*D/(5*(x-2)*(vR-f(x)))
        Pc=moments(0,wc,th,vR,wr);Pr=moments(vR,wr,0,0,0)
    else:
        wc=gc;wr=gc-(D+dd)*vR;th=-4*vR*D/(5*x*x*(x-2)**2)
        Pc=moments(0,wc,0,0,0);Pr=moments(vR,wr,th,0,wc)
    gate=[]
    for j,((Pj,Kj),c0,r0) in enumerate(zip(Ps,Pc,Pr)):
        # P(y)=Pj - Kj*L(y), L(y)=c0/wc.
        G=(r0-vR*Pj)*wc-(wr-vR*Kj)*c0
        gate.append(G.n)

    Vnum=vR.n
    gd=h2(x).n*(x-1).n*Vnum if rf else Vnum
    Gi=[g0//g0.gcd(gd) for g0 in gate]
    if not rf: Gi=[g0//(x.n**(2 if i==0 else 3)) for i,g0 in enumerate(Gi)]

    allG[rf]=Gi

import sympy as S
t1,r1,x1=S.symbols("t r x")
def J(q):return 132*q**5-330*q**4+300*q**3-120*q**2+20*q-1
B1=21120*t1**5-21120*t1**4+7200*t1**3-960*t1**2-40*t1*r1+40*t1-r1*r1+5*r1
Mn=r1**3 + 19008*r1**2*t1**5 - 21120*r1**2*t1**4 + 7200*r1**2*t1**3 - 960*r1**2*t1**2 + 80*r1**2*t1 - 5*r1**2 + 844800*r1*t1**6 - 971520*r1*t1**5 + 414720*r1*t1**4 - 81600*r1*t1**3 + 7360*r1*t1**2 - 240*r1*t1 - 446054400*t1**10 + 892108800*t1**9 - 750182400*t1**8 + 344678400*t1**7 - 94080000*t1**6 + 15513600*t1**5 - 1497600*t1**4 + 76800*t1**3 - 1600*t1**2
MD=16*r1**2
def pf(e,*args):
    vs=args or(t1,r1,x1)
    pol=S.Poly(e,*vs).clear_denoms()[1]
    C=F.fmpz_mpoly_ctx.get([str(v)for v in vs])
    return C.from_dict({key:int(co)for key,co in pol.terms()})
def polsubst(P,qs):
    return sum((int(c)*qs[0]**i*qs[1]**j*qs[2]**k*qs[3]**l for (i,j,k,l),c in P.to_dict().items()),Q(0))
rr=(x1-2)**2/x1**2
a0,r0,b0,c0=subs=tuple(S.cancel(q)for q in (rr,B1.subs(r1,rr),x1,((-4/(3*J(2*t1)))*(J(t1)*(2-x1)-J(2*t1)*(x1-1)/4+(x1-1)*(x1-2)*Mn/MD)-(3*x1*x1+3*x1-14)/12).subs(r1,rr)))
F0=F.fmpz_mpoly_ctx.get(["t","x"])
def hc(e):
    P=S.Poly(e,t1,x1)
    return F0.from_dict({key:int(co)for key,co in P.terms()})
def ha(q):
    y,d=S.fraction(q)
    return hc(y),hc(d)
pairs=[ha(q)for q in subs]
def hom(P):
    deg=P.degrees()
    pw=[([q0**i for i in range(deg[j]+1)],[q1**i for i in range(deg[j]+1)])for j,(q0,q1) in enumerate(pairs)]
    def pp(d,c):
        for j,k in enumerate(d):c*=pw[j][0][k]*pw[j][1][deg[j]-k]
        return c
    return sum(pp(d,F0.constant(c))for d,c in P.to_dict().items())
A=hc(16*J(t1*x1)-x1**3*(3*x1*x1-15*x1+20)*J(2*t1))
G=hom(allG[False][1])
assert sorted((f.degrees(),m)for f,m in A.factor()[1])==[((0,1),1),((5,4),1)]
assert sorted((f.degrees(),m)for f,m in G.factor()[1])==[((0,1),4),((0,1),5),((10,9),1)]
gs=[h for h,m in G.factor()[1]if h.degrees()[0]>0]
fs=[h for h,m in A.factor()[1]if h.degrees()[0]>0]
Q0=[h for h,m in A.factor()[1]if h.degrees()[0]>0][0]
Q1=[h for h,m in G.factor()[1]if h.degrees()[0]>0][0]
s0=Q0.resultant(Q1,"x")
tf=[f for f,m in s0.factor()[1]if f.degrees()[0]>1]
def fp2(P):
  d=P.to_dict()
  return F.fmpz_poly([d.get((i,0),0)for i in range(P.degrees()[0]+1)])
from functools import lru_cache
from itertools import combinations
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

K2=B1*x1*x1-(2*B1+2*r1*r1-2*r1)*x1-4*r1
Rx=r1*r1*x1*x1*(2-x1)+(x1-1)*K2
gg=[('x',hc(x1)),('x-1',hc(x1-1)),('x-2',hc(x1-2)),('J2',hc(J(2*t1))),
    ('B',hc(S.fraction(subs[1])[0])),('delta',hc(S.fraction(subs[3])[0])),
    ('harmonic-x',hc(S.fraction(S.cancel(K2.subs(r1,rr)))[0])),
    ('raw-value',hc(S.fraction(S.cancel(Rx.subs(r1,rr)))[0]))]

# Product verification of the clean elimination, with only constant content ignored.
res=allG[False][0].resultant(allG[False][1],"D")
prod=((x-1)*(3*x*x-15*x+20)*(r*x*x-x*x+4*x-4)*h2(x)*(x-2)**2*r**3).n
assert res==prod or res==-prod or (res.factor()[1]==prod.factor()[1])
print("clean-first affine elimination: rho*x^2=(x-2)^2",flush=True)

# Verify m_2 over the rational function field; denominators are the earned harmonic guards.
sx=S.symbols("Y")
h0= B1*sx*sx-(2*B1+2*r1*r1-2*r1)*sx-4*r1
sf=sx*sx*(2-sx);sk=sx*sx*(sx-1)*(3*sx-7)/3
LL=MD*(J(t1*sx)+3*J(2*t1)*sk/4-sf*(J(t1)*(2-sx)-J(2*t1)*(sx-1)/4))-sf*(sx-1)*(sx-2)*Mn
K=S.QQ.frac_field(t1,r1)
assert S.Poly(LL,sx,domain=K).rem(S.Poly(h0,sx,domain=K)).is_zero
print("true raw marker quadratic coefficient verified by exact harmonic division",flush=True)

assert s0.degrees()==(55,0)
assert sorted((f.degrees()[0],m)for f,m in s0.factor()[1])==[(1,5),(4,2),(5,1),(14,1),(23,1)]
print("exact t projection degree 55; remaining field degrees 4,5,14,23",flush=True)
for Fac in map(fp2,tf):
 if Fac.degree()==23:continue
 a0,d0,G0=field_gcd(Fac,[Q0,Q1],gg)
 want={4:[('x-2',1)],5:[('x-1',1)],14:[('delta',1)]}[Fac.degree()]
 assert a0==1 and len(G0)==1 and d0==want
 print("exact inlet saturation",Fac.degree(),d0,flush=True)
def residue_stage(p,t,z,s,x,rawfirst):
    ctx=F.fmpz_mod_poly_ctx(p);X=ctx([0,1]);O=ctx([1]);Z0=ctx([])
    def inv(u):return pow(int(u)%p,-1,p)
    def val(A,y):return int(A(y)) if isinstance(A,type(X)) else A%p
    def J0(X):return 132*(t*X)**5-330*(t*X)**4+300*(t*X)**3-120*(t*X)**2+20*t*X-1
    def f(X):return X*X*(2-X)
    def k(X):return X*X*(X-1)*(3*X-7)*inv(3)
    def gam(X):return -X**3*(3*X*X-15*X+20)*inv(12)
    S0=-3*J0(2)*inv(4)%p
    R=f(X)-4*(X-1)*(X-z)*(X-s)*inv((2-z)*(2-s))
    Vx=val(R,x)
    def card(ns,a):
        pol=O
        for b in ns:
            if b!=a:pol*=(X-b)*inv(a-b)
        return pol
    def actual(ns,u,v,w,tt=0,vt=0,wt=0):
        M=[(u*u-v)*inv(2),(u**3-v)*inv(3),(u**4+(u-2)*v)*inv(4),(u**5+(u*u+u-3)*v-w)*inv(5)]
        dM=[mi-tt*u**i for i,mi in enumerate(M,1)]
        pool=[]
        for a in ns:
            ca=card(ns,a)
            pool.append(sum(int(ca[j])*dM[j]for j in range(len(ns)))*inv(a)%p)
        raw2=(sum(f(d)*e for d,e in zip(ns,pool))+tt*vt-(1-u)*v)*inv(4)%p
        checksum=(sum(d*f(d)*e for d,e in zip(ns,pool))+tt*u*vt-8*raw2-w-(1-u)*v)%p
        if checksum:return None
        return ((sum(d**5*e for d,e in zip(ns,pool))+tt*u**5)%p,
          (sum(d*d*f(d)*e for d,e in zip(ns,pool))-16*raw2+tt*u*u*vt)%p,
          (sum(k(d)*e for d,e in zip(ns,pool))+4*raw2*inv(3)+tt*wt)%p)
    MP=sum(card([1,2,z],a)*b for a,b in zip([1,2,z],[J0(1)%p,-J0(2)*inv(4)%p,(J0(z)-S0*k(z))*inv(f(z))%p]))
    Wr=(J0(X)-R*MP)*inv(S0)
    Wc=J0(x)*inv(S0)%p
    if not Wc or not Vx:return "bad pair heads"
    Wrx=val(Wr,x);dr=(Wrx-gam(x)+(3*x*x+3*x-14)*Vx*inv(12))%p;dc=(Wc-gam(x))%p
    if val(Wr,s)!=k(s)%p or (dr if rawfirst else dc):return "old marker mismatch"
    K=((x-2)*(Vx-f(x)) if rawfirst else x*x*(x-2)**2)%p
    if not K: return "bad first seed"
    tt=4*inv(5)*(dc if rawfirst else dr)*inv(K)%p
    if not tt:return "bad paired tap"
    ns0=[1,2,z,s]
    ca=actual(ns0,x,0,Wc,tt,Vx,Wrx) if rawfirst else actual(ns0,x,0,Wc)
    ra=actual(ns0,x,Vx,Wrx) if rawfirst else actual(ns0,x,Vx,Wrx,tt,0,Wc)
    u6=actual([1,2],z,f(z)%p,k(z)%p)
    u7=actual([1,2,z],s,f(s)%p,k(s)%p)
    if any(vv is None for vv in [ca,ra,u6,u7]):return "old actual moments fail"
    L0=(-1)+(X-2)*(((ca[0]-x**6*inv(6))*inv(Wc)+1)*inv(x-2)%p)
    L1=3+(X-2)*((ca[1]*inv(Wc)-3)*inv(x-2)%p)
    L2=(X-2)*(ca[2]*inv(Wc*(x-2))%p)
    dat=[]
    for m,vec in [(z,u6),(s,u7)]:
        dat.append([((u0-(m**6*inv(6) if j==0 else 0)-val(L,m)*k(m))*inv(f(m)))%p for j,(u0,L)in enumerate(zip(vec,[L0,L1,L2]))])
    P0,P1,P2=[sum(card(ns0,d)*v for d,v in zip(ns0,l0))for l0 in zip([-inv(6),0,0],[5*inv(3),-1,0],*dat)]
    err=[(q-(x**6*inv(6) if j==0 else 0)-val(L,x)*Wrx-val(P,x)*Vx)%p for j,(q,L,P)in enumerate(zip(ra,[L0,L1,L2],[P0,P1,P2]))]
    if any(err):return ("old raw actual sixth mismatch",err)
    ns=[*ns0,x];vs=[f(q)%p for q in ns0]+[0]
    ws=[k(q)%p for q in ns0]+[Wc]
    out=[]
    for st,v,w,guards in [("raw",R,Wr,[1,2,z,s,x]),("clean",Z0,J0(X)*inv(S0),[2,x])]:
        mm=[(X*X-v)*inv(2),(X**3-v)*inv(3),(X**4+(X-2)*v)*inv(4),(X**5+(X*X+X-3)*v-w)*inv(5),X**6*inv(6)+P0*v+L0*w]
        Us=[sum(int(card(ns,d)[i])*mm[i]for i in range(5))*inv(d)for d in ns]
        tx=(w-(1-X)*v - sum((d-2)*u0*e for d,u0,e in zip(ns,vs,Us)))*inv((x-2)*Vx)
        tap4=(sum(u0*e for u0,e in zip(vs,Us))+Vx*tx-(1-X)*v)*inv(4)
        Fa=sum(d*d*u0*e for d,u0,e in zip(ns,vs,Us))-16*tap4+x*x*Vx*tx-P1*v-L1*w
        Fb=sum(w0*e for w0,e in zip(ws,Us))+4*tap4*inv(3)+(Wrx-Wc)*tx-P2*v-L2*w
        g=O
        for a0 in guards:g*=X-a0
        aa,ra=divmod(Fa,g);bb,rb=divmod(Fb,g)
        if ra or rb:return ("old donors fail",st,str(ra),str(rb))
        out.append((st,aa.degree(),bb.degree(),aa.gcd(bb).degree(),str(aa),str(bb)))
    return out

pr,tv,x0=37,12,20
Fac=[Fac for Fac in map(fp2,tf)if Fac.degree()==23][0]
assert Fac[0]==-108
ctx=F.fmpz_mod_poly_ctx(pr);X=ctx([0,1]);QF=ctx(list(Fac))
assert QF.degree()==23 and QF(tv)==0 and QF.derivative()(tv)!=0
def val_t(P0,t):
    deg=P0.degrees()[1];out=[0]*(deg+1)
    for(i,j),v in P0.to_dict().items():out[j]=(out[j]+int(v)*pow(t,i,pr))%pr
    return ctx(out)
ar,br=val_t(Q0,tv),val_t(Q1,tv)
assert ar.degree()==Q0.degrees()[1] or br.degree()==Q1.degrees()[1]
assert ar.gcd(br)==X-x0
rr=(x0-2)**2*pow(x0*x0,-1,pr)%pr
b0=(21120*tv**5-21120*tv**4+7200*tv**3-960*tv**2-40*tv*rr+40*tv-rr*rr+5*rr)%pr
assert (rr,b0)==(33,31) and tv and J(2*tv)%pr
hr=b0*X**2-(2*b0+2*rr*rr-2*rr)*X-4*rr
zz=[8,12]
assert hr.degree()==2 and all(hr(z)==0 and hr.derivative()(z)!=0 for z in zz)
assert len({0,1,2,x0,*zz})==6
print("good place 37: t=12 x=20 rho=33 B=31; harmonic labels 8,12",flush=True)
goal=[('raw',1,1,0,'25*x + 32','x + 30'),('clean',4,4,0,'35*x^4 + 18*x^3 + 20*x^2 + 9*x + 7','30*x^4 + 20*x^3 + 35*x^2 + 20*x + 19')]
for z,s in [zz,zz[::-1]]:
    out=residue_stage(pr,tv,z,s,x0,False)
    assert out==goal
    print("harmonic assignment",z,s,"both exact stage-ten statuses",out,flush=True)

# Independent raw-first real branch. All construction below uses exact integer maps.
C3=F.fmpz_mpoly_ctx.get(["t","r","x"])
C2=F.fmpz_mpoly_ctx.get(["t","r"])
def H3(e):
    p=S.Poly(e,t1,r1,x1)
    return C3.from_dict({key:int(co)for key,co in p.terms()})
def Rat3(e):
    a,b=S.fraction(S.cancel(e))
    return H3(a),H3(b)
def Hom3(P,pairs):
    deg=P.degrees()
    pw=[([a**i for i in range(deg[j]+1)],[b**i for i in range(deg[j]+1)])for j,(a,b) in enumerate(pairs)]
    def block(idx,c):
        for j,k in enumerate(idx): c*=pw[j][0][k]*pw[j][1][deg[j]-k]
        return c
    return sum(block(d,C3.constant(c))for d,c in P.to_dict().items())
def Fact3(P):
    return sorted((q.degrees(),m)for q,m in P.factor()[1])
def rt(P):
    for u in C3.gens()[:2]:
       while P and not P%u:P//=u
    return P
def ToT(P):
    d=P.to_dict()
    return F.fmpz_poly([d.get((i,0,0),0)for i in range(P.degrees()[0]+1)])
def Re2(q):
    assert q.degrees()[2]==0
    return C2.from_dict({(i,j):c for(i,j,k),c in q.to_dict().items()})
S1=-3*J(2*t1)/4;T1=x1**3*(3*x1*x1-15*x1+20)
Delta1=(J(t1)*(2-x1)-J(2*t1)*(x1-1)/4+(x1-1)*(x1-2)*Mn/MD)/S1-(3*x1*x1+3*x1-14)/12
RRx=x1*x1*(2-x1)+(x1-1)*(B1*x1*(x1-2)+2*r1*(1-r1)*x1-4*r1)/r1**2
Praw=Rat3(J(t1*x1)+S1*T1/12-S1*RRx*Delta1)[0]
assert Fact3(Praw)==[((0,0,1),1),((0,0,1),1),((5,2,2),1),((10,3,1),1)]
Kr=[q for q,m in Praw.factor()[1]if q.degrees()==(10,3,1)][0]
pairs=list(map(Rat3,[r1,B1,x1,Delta1]))
P6r=Hom3(allG[True][1],pairs)
assert Fact3(P6r)==[((0,0,1),1),((15,5,4),1)]
Sh=[q for q,m in P6r.factor()[1]if q.degrees()==(15,5,4)][0]
EM2=2*r*r*x*x-11*r*r*x+2*r*x-2*r+B*x*x-B*x
EM3=2*r*r*x*x*x+r*r*x*x-4*r*r*x-5*r*x*x+16*r*x-12*r-2*B*x*x*x+6*B*x*x-4*B*x
Re=allG[True][0].resultant(allG[True][1],"D")
assert Re.factor()[1]==(r*x*x*(x-2)*EM2*EM3).n.factor()[1]
Br=[Hom3(V.n,pairs)for V in [EM2,EM3]]
print("raw-first affine elimination leaves the two stated clock factors",flush=True)

def eval_at(G,K,rr):
    q=F.fmpq_poly([0,1]);out=[F.fmpq_poly([])]*(G.degrees()[2]+1)
    tg=[q**i%K for i in range(G.degrees()[0]+1)]
    rg=[rr**i%K for i in range(G.degrees()[1]+1)]
    for(i,j,k),c in G.to_dict().items():out[k]=(out[k]+tg[i]*rg[j]*c)%K
    while out and not out[-1]:out.pop()
    return out
def raw_clock_and_zero_guards(Fac,Rho,Gate):
    K=F.fmpq_poly(list(Fac));rr=-Rho[0]
    def tr(P,z):
       g=F.fmpq_poly([])
       for c in eval_at(P,K,rr)[::-1]:g=(g*z+c)%K
       return g
    a=eval_at(Kr,K,rr)
    assert len(a)==2
    g,iv,v0=a[1].xgcd(K)
    assert g.degree()==0
    x0=(-a[0]*iv/g[0])%K
    assert not tr(Gate,x0) and not tr(Sh,x0)
    guards=[('x-2',H3(x1-2)),('delta',Rat3(Delta1)[0]),('clean head',H3(J(t1*x1)))]
    return [name for name,q in guards if not tr(q,x0)]
spec={}
for idx,Gate in enumerate(Br):
    P,Qr,Ur=[rt(v0)for v0 in [Gate.resultant(Kr,"x"),Sh.resultant(Kr,"x"),Gate.resultant(Sh,"x")]]
    ds=[v0.degrees() for v0 in [P,Qr,Ur]]
    assert ds==[[(20,6,0),(45,13,0),(30,10,0)],[(30,10,0),(45,13,0),(50,17,0)]][idx]
    res=[ToT(a.resultant(b,"r"))for a,b in combinations([P,Qr,Ur],2)]
    want=[[295,215,475],[478,588,798]][idx]
    assert [v0.degree() for v0 in res]==want
    pp=res[0].gcd(res[1]).gcd(res[2])
    assert sorted((F0.degree(),int(F0[0]),m)for F0,m in pp.factor()[1])==[
       [(1,0,16),(4,1,15),(9,-7,1),(9,-3,1),(36,648,1)],
       [(1,0,51),(4,1,48),(55,-285327306081,1)]][idx]
    print("raw projected degrees",idx,want,"verified all irreducible factors",flush=True)
    for Fac,k0 in pp.factor()[1]:
        if Fac.degree()==1:continue
        if Fac.degree()==55:
          spec[55]=(Fac,[P,Qr,Ur],[Gate,Sh,Kr]);continue
        n0,g0,Rho=field_gcd(Fac,list(map(Re2,[P,Qr,Ur])),[("rho",Re2(H3(r1)))])
        if Fac.degree()==4:
           assert n0==(3 if idx==0 else 6) and len(Rho)==1 and len(g0)==n0
           print("raw quartic",idx,"rho zero multiplicity",n0,flush=True);continue
        assert n0==1 and len(Rho)==2 and not g0
        bad=raw_clock_and_zero_guards(Fac,Rho,Gate)
        assert bad==(['x-2','delta'] if Fac[0]==-7 else ['clean head'])
        print("raw exact saturated field",Fac.degree(),Fac[0],bad,flush=True)

Fac,tri,polx=spec[55]
pr,tv,rv,x0=19,2,13,4
ctx=F.fmpz_mod_poly_ctx(pr);TF=ctx(list(Fac));X=ctx([0,1])
assert TF.degree()==55 and TF(tv)==0 and TF.derivative()(tv)!=0
def val3(P0,tt,rr=None):
    az=1 if rr is None else 2
    deg=P0.degrees()[az];out=[0]*(deg+1)
    for(keys,v)in P0.to_dict().items():
        i,j,k=keys;idx=keys[az]
        out[idx]=(out[idx]+int(v)*pow(tt,i,pr)*(1 if rr is None else pow(rr,j,pr)))%pr
    return ctx(out)
def gcd3(A):return A[0].gcd(A[1]).gcd(A[2])
reds=[val3(a,tv)for a in tri]
assert any(a.degree()==b.degrees()[1]for a,b in zip(reds,tri)) and gcd3(reds)==X-rv
reds_x=[val3(a,tv,rv)for a in polx]
assert any(a.degree()==b.degrees()[2]for a,b in zip(reds_x,polx)) and gcd3(reds_x)==X-x0
assert J(2*tv)%pr!=0 and tv and rv and x0
Bmod=int(val3(H3(B1),tv)(rv))
assert Bmod==14
Hr=Bmod*X**2-(2*Bmod+2*rv**2-2*rv)*X-4*rv
zz=[10,17]
assert Hr.degree()==2 and all(Hr(q)==0 and Hr.derivative()(q)!=0 for q in zz)
assert len({0,1,2,x0,*zz})==6
print("raw good place 19: t=2 rho=13 x=4 B=14; harmonic labels 10,17",flush=True)
goal=[('raw',1,1,0,'5*x + 8','13*x + 11'),('clean',4,4,0,'14*x^4 + 18*x^3 + 4*x^2 + 12*x + 7','15*x^4 + 5*x^3 + 10*x^2 + 12*x + 3')]
for z,s in [zz,zz[::-1]]:
    out=residue_stage(pr,tv,z,s,x0,True)
    assert out==goal
    print("raw-first harmonic assignment",z,s,"both exact stage-ten statuses",out,flush=True)
