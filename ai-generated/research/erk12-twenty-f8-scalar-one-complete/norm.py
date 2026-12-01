"""Regenerate the characteristic-zero scalar-one norm and bind its exact factors."""
import time
from pathlib import Path
from math import prod
from replay import integer_factors, read_factors
from flint import fmpq as QQ, fmpq_poly as P
import sympy as S
st=time.perf_counter()
def log(*a):print(f"{time.perf_counter()-st:8.2f}",*a,flush=True)
z0=P(); one=P([1]); L0=P([0,1])
def q(x):return QQ(str(x))
def zval(p):
    if isinstance(p,P):return p
    return P([q(p)])
class R:
    __slots__=("n","d")
    def __init__(self,n=0,d=one):
        if isinstance(n,R):self.n,self.d=n.n,n.d;return
        a,b=zval(n),zval(d)
        assert b
        if not a:self.n,self.d=z0,one;return
        if b!=one:
            m=b.leading_coefficient()
            if m!=1:a,b=a/m,b/m
            g=a.gcd(b)
            if g.degree()>0:a,b=a//g,b//g
        self.n,self.d=a,b
    def __bool__(a):return bool(a.n)
    def __neg__(a):return R(-a.n,a.d)
    def __add__(a,b):
        b=R(b)
        if a.d==b.d:return R(a.n+b.n,a.d)
        g=a.d.gcd(b.d)
        A,B=a.d//g,b.d//g
        return R(a.n*B+b.n*A,a.d*B)
    __radd__=__add__
    def __sub__(a,b):return a+-R(b)
    def __rsub__(a,b):return R(b)+-a
    def __mul__(a,b):
        b=R(b)
        g=a.n.gcd(b.d);h=b.n.gcd(a.d)
        return R((a.n//g)*(b.n//h),(a.d//h)*(b.d//g))
    __rmul__=__mul__
    def __truediv__(a,b):
        b=R(b)
        return a*R(b.d,b.n)
    def __rtruediv__(a,b):return R(b)/a
    def __eq__(a,b):
        b=R(b);return a.n==b.n and a.d==b.d
    def __pow__(a,n):
        if n<0:return (1/a)**(-n)
        return R(a.n**n,a.d**n)
    def dgs(a):return a.n.degree(),a.d.degree()
RZ=R(0);RO=R(1)

def lcm(a,b):return a*(b//a.gcd(b))
def pack(vals):
    D=one
    for a in vals:D=lcm(D,a.d)
    return [a.n*(D//a.d)for a in vals],D
def polyS(f,c):
    return P([q(a)for a in reversed(S.Poly(f,c).all_coeffs())])
def tracepowers(mon):
    d=len(mon)-1
    p=[mon[-1]*d]
    for k in range(1,d):
        s=mon[d-k]*k
        for i in range(1,k):s=s+mon[d-i]*p[k-i]
        p.append(-s)
    return p
def newton(tr):
    E=[tr[0]*0+1]
    for k in range(1,len(tr)+1):
        x=tr[0]*0
        for i in range(1,k+1):x=x+E[k-i]*tr[i-1]*((-1)**(i-1))
        E.append(x/k)
    return E

l,t,y,X=S.symbols("l t y X")
Q=S.Rational
G=lambda x:x**5-5*x**4/2+Q(25,11)*x**3-Q(10,11)*x*x+Q(5,33)*x-Q(1,132)
H=lambda x:x**4-2*x**3+Q(4,3)*x*x-x/3+Q(1,42)
A=-t*t*(t-l)**2*(2*l*t-3*l-4*t+5)/(l-1)**3
B=-t*t*(t-1)**2*(-5*l*l+4*l*t+3*l-2*t)/(l**3*(l-1)**3)
U0=l**3*(6*l*l-15*l+10)
U=S.cancel((U0*(G(t)-G(l)*B)-G(l)*A)/(t-l))
F=S.Poly(S.numer(U),t,l,domain=S.QQ).clear_denoms()[1].primitive()[1]
from replay import source
assert S.Poly(F.as_expr(), l,t,domain=S.QQ).monic()==S.Poly(source.F,l,t,domain=S.QQ).monic()
pT=[R(polyS(S.Poly(F.as_expr(),t).nth(i),l))for i in range(5)]
lc=pT[-1]
monT=[x/lc for x in pT]
powT=[[RO if i==j else RZ for j in range(4)]for i in range(4)]
for i in range(4,7):
    ys=[RZ]+powT[-1]
    c=ys.pop()
    powT.append([a-b*c for a,b in zip(ys,monT)])
PD=one
for row in powT:
    for v in row:PD=lcm(PD,v.d)
PM=[[(j,v.n*(PD//v.d))for j,v in enumerate(row)if v]for row in powT]
trT=tracepowers(monT)
class T:
    __slots__=("n","d")
    def __init__(self,x=0,a=None):
        if isinstance(x,T):self.n,self.d=x.n,x.d;return
        if a is None:
            p=R(x);self.n,self.d=[p.n,z0,z0,z0],p.d;return
        D=a
        ns=x
        if not any(ns):self.n,self.d=[z0]*4,one;return
        if D!=one:
            m=D.leading_coefficient()
            if m!=1:ns,D=[v/m for v in ns],D/m
            g=D
            for v in ns:
                if v:g=g.gcd(v)
                if g.degree()<=0:break
            if g.degree()>0:ns,D=[v//g for v in ns],D//g
        self.n,self.d=ns,D
    def __bool__(a):return any(a.n)
    def __eq__(a,b):b=T(b);return a.n==b.n and a.d==b.d
    def __neg__(a):return T([-v for v in a.n],a.d)
    def __add__(a,b):
        b=T(b)
        if not a:return b
        if not b:return a
        if a.d==b.d:return T([u+v for u,v in zip(a.n,b.n)],a.d)
        g=a.d.gcd(b.d);D,E=a.d//g,b.d//g
        return T([u*E+v*D for u,v in zip(a.n,b.n)],a.d*E)
    __radd__=__add__
    def __sub__(a,b):return a+-T(b)
    def __rsub__(a,b):return T(b)+-a
    def __mul__(a,b):
        b=T(b)
        if not a or not b:return TZ
        if not any(a.n[1:]):return T([a.n[0]*v for v in b.n],a.d*b.d)
        if not any(b.n[1:]):return T([b.n[0]*v for v in a.n],a.d*b.d)
        co=[z0]*7
        for i,u in enumerate(a.n):
            if u:
                for j,v in enumerate(b.n):
                    if v:co[i+j]+=u*v
        out=[z0]*4
        for i,u in enumerate(co):
            if u:
                for j,v in PM[i]:out[j]+=u*v
        return T(out,a.d*b.d*PD)
    __rmul__=__mul__
    def tr(a):return sum((R(n,a.d)*u for n,u in zip(a.n,trT)),RZ)
    def norm(a):
        p=a; ss=[p.tr()]
        for k in range(1,4):p=p*a;ss.append(p.tr())
        return newton(ss)[4]
    def inv(a):
        if not any(a.n[1:]):return T(R(a.d,a.n[0]))
        p=a;os=[a];ss=[a.tr()]
        for k in range(1,4):
            p=p*a;os.append(p);ss.append(p.tr())
        _,e1,e2,e3,e4=newton(ss)
        assert e4
        return ((-os[2]+os[1]*e1-os[0]*e2+T(e3))*T(1/e4))
    def __truediv__(a,b):return a*T(b).inv()
    def __rtruediv__(a,b):return T(b)*a.inv()
    def __pow__(a,n):
        if n<0:return a.inv()**(-n)
        if n==0:return TO
        p=a**(n//2)
        return p*p*a if n%2 else p*p
    def dgs(a):return [v.degree()for v in a.n],a.d.degree()
TZ=T(0);TO=T(1)
lt=T(R(L0));tt=T([z0,one,z0,z0],one)
def evalT(f):
    co=S.Poly(f,t).all_coeffs()
    x=TZ
    for v in co:x=x*tt+T(R(polyS(v,l)))
    return x
dS=S.cancel((H(l)*G(t)-H(t)*G(l))/(t-l))
NN=S.cancel(dS*(y-l)*G(y)+G(t)*(G(l)*H(y)-H(l)*G(y)))
MM=S.cancel(NN.subs(y,1-X)/((1-X-l)*(1-X-t)))
d=evalT(dS);di=d.inv()
log("T rational degrees d/dinv",d.dgs(),di.dgs())
MMT=[evalT(S.Poly(MM,X).nth(i))*di for i in range(5)]
assert MMT[-1]==TO
e1,e2,e3,e4=[(-1)**(i+1)*MMT[3-i]for i in range(4)]
g=T(Q(1,132))
nu=evalT(U0)
DT=evalT(NN.subs(y,1))*g*nu
NT=-DT-evalT(NN.subs(y,0))*(g*nu-evalT(G(l)))
def padd(p,q,m=TO):
    n=max(len(p),len(q))
    return [a+m*b for a,b in zip(p+[TZ]*(n-len(p)),q+[TZ]*(n-len(q)))]
def pmul(p,q):
    o=[TZ]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):o[i+j]=o[i+j]+a*b
    return o
zz=[TZ,TO]
B0=[e1,T(-2)]
s0=[e1,T(-1)]
WW=padd([e2],pmul(zz,s0),T(-1))
AA=padd([e3],pmul(zz,WW),T(-1))
RR=padd(pmul(WW,B0),AA,T(-1))
S6=padd(pmul(AA,RR),[x*e4 for x in pmul(B0,B0)],T(-1))
assert S6[-1]==TO and len(S6)==7
bs=T(e1/2);az=TZ
for k in reversed(AA):az=az*bs+k
guard=az.norm()
log("exact t-norm of pair guard e1/2",guard.dgs())
log("sextic coefficient degrees",[u.dgs()for u in S6])

# Six-dimensional monic quotient in selected unordered pair sum.
zpow=[[TO if i==j else TZ for j in range(6)]for i in range(6)]
for j in range(6,11):
    a=[TZ]+zpow[-1]
    c=a.pop()
    zpow.append([v-u*c for v,u in zip(a,S6)])
log("precomputed sextic reduction")
trZ=tracepowers(S6)
def trim(v):return v+[TZ]*(6-len(v))
class Z:
    __slots__=("c",)
    def __init__(self,v=0):self.c=v.c if isinstance(v,Z) else trim(v if isinstance(v,list) else [T(v)])
    def __neg__(a):return Z([-v for v in a.c])
    def __add__(a,b):
        b=Z(b);return Z([x+y for x,y in zip(a.c,b.c)])
    __radd__=__add__
    def __sub__(a,b):return a+-Z(b)
    def __rsub__(a,b):return Z(b)+-a
    def __mul__(a,b):
        b=Z(b)
        if not any(a.c[1:]):return Z([a.c[0]*v for v in b.c])
        if not any(b.c[1:]):return Z([b.c[0]*v for v in a.c])
        out=[TZ]*11
        for i,x in enumerate(a.c):
            if x:
                for j,y in enumerate(b.c):
                    if y:out[i+j]=out[i+j]+x*y
        vals=out[:6]
        for z,v in zip(zpow[6:],out[6:]):
            if v:vals=[x+y*v for x,y in zip(vals,z)]
        return Z(vals)
    __rmul__=__mul__
    def __truediv__(a,b):return Z([v/b for v in a.c])
    def __pow__(a,n):
        if n==0:return ZO
        p=a**(n//2)
        return p*p*a if n&1 else p*p
    def tr(a):return sum((v*w for v,w in zip(a.c,trZ)),TZ)
ZZ=Z(0);ZO=Z(1)
B=Z(B0);zp=Z(zz);zc=Z(s0)
# Synthetic inverse of B=e1-2z using the monic sextic. Its only
# possible additional poles are captured by guard = Norm(A(e1/2)).
D=TZ
for a in reversed(S6):D=D*bs+a
synth=[TZ]*6; acc=TZ
for j in range(6,-1,-1):
    if j<6:synth[j]=acc
    acc=S6[j]+bs*acc
assert acc==D
ID=(2*D).inv()
Binv=Z([a*ID for a in synth])
assert (B*Binv).c==ZO.c
Pa=zp;Pb=Z(AA)*Binv;Qa=zc;Qb=Z(WW)-Pb
log("unscaled pair residue denominators",[v.dgs()for v in Pb.c])
def pairmul(a,b,s,p):
    x,y=a;u,v=b
    yv=y*v
    return (x*u-yv*p,x*v+y*u+yv*s)
def reduce2(f,s,p):
    u,v=ZZ,ZZ
    for k in reversed(f):u,v=k-v*p,u+v*s
    return u,v
def twist(a,b):return a[1]*b[0]-a[0]*b[1]
def trG(a):return reduce2(a,Pa,Pb)
def qr(a):return reduce2(a,Qa,Qb)
def pairnorm(a,s,p):
    x,y=a
    return x*x+s*x*y+p*y*y
gp=[Z(Q(n))for n in [Q(-1,132),Q(5,33),Q(-10,11),Q(25,11),Q(-5,2),1]]
Gh=trG(gp);Gg=pairnorm(Gh,Pa,Pb)
fg=[Z(DT)*a for a in gp]+[ZZ]
fg=[a+b*Z(NT)for a,b in zip(fg,[ZZ]+gp)]
Ga=trG(fg);Gxa=trG([ZZ]+gp);Gq=qr(gp)
log("unscaled pair G/F computations")
base=[ZZ,-Pb,Pb+Pa,-Pa-ZO,ZO]
QQs=[];DDs=[]
for j in (0,1):
    I=[ZZ]+[v/(i+1)for i,v in enumerate([ZZ]*j+base)]
    Ip=trG(I)
    x=sum(I,ZZ)
    Qh=Z(g)*twist(Ga,Ip)+Gg*Z(DT)*x
    A,Bb=twist(Gxa,Ip),twist(Gh,Ip)
    xq,yq=qr(I)
    v0,v1=pairmul(Gq,(A,-Bb),Qa,Qb)
    QQs.append(Qh); DDs.append((Gg*xq-v0,Gg*yq-v1))
    log("unscaled Q,D completed",j)
Z0,Z1=[QQs[0]*x-QQs[1]*y for x,y in zip(DDs[1],DDs[0])]
a=pairnorm((Z0,Z1),Qa,Qb)
log("complementary 2-norm completed",[v.dgs()for v in a.c])
# Strip the common base content before forming powers, keeping it
# as a separate candidate polynomial to preserve any exact zero.
den=one
for v in a.c:den=lcm(den,v.d)
nums=[[u*(den//v.d)for u in v.n]for v in a.c]
factor=next(u for rr in nums for u in rr if u)
for rr in nums:
    for u in rr:
        if u and factor.degree()>0:factor=factor.gcd(u)
log("common norm input content / denominator",factor.degree(),den.degree())
ratio=lambda f:f/f.leading_coefficient()
guard_factors=integer_factors()
gp=[ratio(P(f.coeffs())) for f in guard_factors]
assert den==gp[4]**7*gp[5]**23*gp[7]*gp[8]
assert ratio(factor)==gp[1]**2*gp[0]**2*gp[2]**6*gp[3]**6
a=Z([T([v//factor for v in row],one)for row in nums])
v=a; tt=[v.tr()]
for k in range(1,6):
    v=v*a
    tt.append(v.tr())
    log("sextic trace power",k+1,tt[-1].dgs())
F1=newton(tt)[6]
log("pair resultant exact degree",F1.dgs())
F2=F1.norm()
log("T norm degree",F2.dgs())
assert F1.dgs()==([2691]*4,75)
assert F2.dgs()==(10464,0) and F2.d==one
# Factor the raw norm by exact multiplication/division on integer polynomials.
f=F2.n.numer()
f=f//f.content()
log("primitive raw norm",f.degree(),f.height_bits())
powers=(24,0,24,24,108,462,36,24,24)
denProduct=prod(g**m for g,m in zip(guard_factors,powers))
assert denProduct.degree()==9240
r,rem=divmod(f,denProduct)
assert not rem and r.degree()==1224
fs=read_factors()
res=prod(a**m for a,m in zip(fs,(1,2,9,9,12,12,36)))
assert r==res or r==-res
assert tuple((x.degree(),m) for x,m in r.factor_squarefree()[1])==((528,1),(96,2),(32,9),(6,12),(4,36))
log("raw and saturated factor products exactly match",f.degree(),r.degree())
