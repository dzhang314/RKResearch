#!/usr/bin/env python3
import sympy as S,flint as F
t,rho,x=S.symbols("t rho x");p=2*t
BJ=S.Matrix(5,5,lambda i,j:S.factorial(i+1)*S.factorial(j+1)/S.factorial(i+j+4))
d=S.Matrix([[j*p**(j-1)-(rho if j==1 else 0)for j in range(1,6)]])*BJ.inv()
mu1=S.expand((d*S.Matrix([S.Rational(1,(i+2)*(i+3))for i in range(5)]))[0])
# i=0 corresponds to exponent 1.
check=S.expand(p*mu1-10*rho*(rho-1))
def J(x):return 132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
Q=(1-4*rho)*x*x+(10*rho-4)*x+4
EE=16*J(t*x)-x**3*(3*x*x-15*x+20)*J(2*t)
r0=S.Poly(EE,x).rem(S.Poly(Q,x)).as_expr()
C=F.fmpz_mpoly_ctx.get(["t","rho"]);t0,r0v=C.gens()
def pm(a):
    b=S.Poly(S.fraction(S.cancel(a))[0],t,rho).clear_denoms()[1].primitive()[1]
    return C.from_dict({ks:int(v)for ks,v in b.terms()})
AA=pm(check); G=[pm(S.Poly(r0,x).nth(i))for i in range(2)]
assert AA.degrees()==(5,2) and [a.degrees() for a in G]==[(5,4)]*2
def uu(a):
  d=a.to_dict()
  return F.fmpz_poly([d.get((i,0),0)for i in range(a.degrees()[0]+1)])
A,B,D=map(uu,[AA.resultant(G[0],"rho"),AA.resultant(G[1],"rho"),G[0].resultant(G[1],"rho")])
assert (A.degree(),B.degree(),D.degree())==(25,30,40)
fac=A.gcd(B).gcd(D).factor()
assert sorted((h.degree(),m) for h,m in fac[1])==[(1,1),(14,1)]
assert [(h,m) for h,m in fac[1] if h.degree()==1]==[(F.fmpz_poly([0,1]),1)]
print("characteristic-zero projection: degrees 25,30,40; primitive gcd t times irreducible degree 14",flush=True)

FF=[h for h,a in A.gcd(B).gcd(D).factor()[1]if h.degree()==14][0]
fp=S.Poly(sum(int(v)*t**i for i,v in enumerate(FF)),t)

K=F.fmpq_poly(list(FF)); zero=F.fmpq_poly([])
def red(a):return a%K
def inv(a):
 g,u,v=a.xgcd(K)
 assert g.degree()==0
 return red(u/g[0])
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
G0=gcd(gcd(lift(AA),lift(G[0])),lift(G[1]))
assert len(G0)==2 and G0[1]==1
print("exact common rho degree over inlet number field: 1",flush=True)

zz=S.symbols("z")
def f(x):return x*x*(2-x)
def k(x):return x*x*(x-1)*(3*x-7)/3
S0=-3*J(2*t)/4
A0=S.Poly(J(t*x)-S0*k(x)-f(x)*(J(t)*(2-x)-J(2*t)*(x-1)/4),x)
B0=S.Poly(f(x)*(x-1)*(x-2),x)
snum=4-2*zz;sden=2-(1-rho)*zz
def homog(P):return sum(P.nth(j)*snum**j*sden**(5-j)for j in range(6))
H0=S.Poly(A0.eval(zz)*homog(B0)-B0.eval(zz)*homog(A0),t,rho,zz).clear_denoms()[1].primitive()[1]
CZ=F.fmpz_mpoly_ctx.get(["t","rho","z"])
Hq=CZ.from_dict({k:int(v)for k,v in H0.terms()})
def dz(a):return CZ.from_dict({key:int(v) for key,v in S.Poly(a,t,rho,zz).terms()})
inside=[zz-1,rho,(rho+1)*zz-2,(rho-1)*zz**2+4*zz-4,zz**2,(zz-2)**2]
prod=dz(S.prod(inside))
lo,qr=divmod(Hq,prod)
assert not qr and lo.degrees()==(5,2,2)
assert Hq==prod*lo
print("fresh donor factorization: guarded factors times a quadratic",flush=True)


def stage10(p,t,z,s,a,b):
    ctx=F.fmpz_mod_poly_ctx(p)
    X=ctx([0,1]);O=ctx([1]);Z0=ctx([])
    def inv(u):return pow(int(u)%p,-1,p)
    def val(A,x0):return int(A(x0)) if isinstance(A,type(X)) else A%p
    def JJ(X):return 132*(t*X)**5-330*(t*X)**4+300*(t*X)**3-120*(t*X)**2+20*t*X-1
    def f(X):return X*X*(2-X)
    def k(X):return X*X*(X-1)*(3*X-7)*inv(3)
    def gamm(X):return -X**3*(3*X*X-15*X+20)*inv(12)
    S0=-3*JJ(2)*inv(4)%p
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
            out.append(sum(int(ca[j])*M[j]for j in range(len(ns)))*inv(a)%p)
        return out
    def actual(ns,x,v,w):
        us=tap(ns,x,v,w)
        M2=sum(d**2*e for d,e in zip(ns,us))
        M3=sum(d**3*e for d,e in zip(ns,us))
        raw2=(2*M2-M3-(1-x)*v)*inv(4)%p
        checksum=(sum(d*f(d)*e for d,e in zip(ns,us))-8*raw2-w-(1-x)*v)%p
        if checksum:raise ArithmeticError("old first marked cubic inconsistency")
        return (sum(d**5*e for d,e in zip(ns,us))%p,(sum(d*d*f(d)*e for d,e in zip(ns,us))-16*raw2)%p,(sum(k(d)*e for d,e in zip(ns,us))+4*raw2*inv(3))%p)
    M0=[JJ(1)%p,-JJ(2)*inv(4)%p,(JJ(z)-S0*k(z))*inv(f(z))%p]
    MP=sum(card([1,2,z],a)*b for a,b in zip([1,2,z],M0))
    Wr=(JJ(X)-R*MP)*inv(S0)
    if val(Wr,s)!=k(s)%p or any((JJ(a)-S0*gamm(a))%p for a in [a,b]):return "old markers fail"
    ns0=[1,2,z,s]
    W8=gamm(a)%p;W9=gamm(b)%p
    try:
        u8=actual(ns0,a,0,W8);u9=actual(ns0,b,0,W9)
        u6=actual([1,2],z,f(z)%p,k(z)%p)
        u7=actual([1,2,z],s,f(s)%p,k(s)%p)
    except ArithmeticError: return "old actual moments fail"
    L0=(-1)+(X-2)*(((u8[0]-a**6*inv(6))*inv(W8)+1)*inv(a-2)%p)
    L1=3+(X-2)*((u8[1]*inv(W8)-3)*inv(a-2)%p)
    L2=(X-2)*(u8[2]*inv(W8*(a-2))%p)
    if [(u9[0]-b**6*inv(6))%p,u9[1],u9[2]]!=[val(l,b)*W9%p for l in [L0,L1,L2]]:return "old clean9 affine moments fail"
    dat=[]
    for m,z0,vec in [(z,z,u6),(s,s,u7)]:
        dat.append([((x0-(m**6*inv(6) if j==0 else 0)-val(L,m)*k(m))*inv(f(m)))%p for j,(x0,L) in enumerate(zip(vec,[L0,L1,L2]))])
    P0,P1,P2=[sum(card(ns0,d)*v for d,v in zip(ns0,l0))for l0 in zip([-inv(6),0,0],[5*inv(3),-1,0],*dat)]
    ns=[1,2,z,s,a,b]
    lead=[(d-2)*f(d)%p if d in ns0 else 0 for d in ns]
    M=F.fmpz_mod_mat([[d**i%p for d in ns]for i in range(1,6)]+[lead],F.fmpz_mod_ctx(p))
    if not M.det():return 'six tap matrix singular'
    iv=M.inv()
    out=[]
    for st,v,w,guards in [("raw",R,Wr,[1,2,z,s]),("clean",Z0,JJ(X)*inv(S0),[2,a,b])]:
        mom=[(X*X-v)*inv(2),(X**3-v)*inv(3),(X**4+(X-2)*v)*inv(4),(X**5+(X*X+X-3)*v-w)*inv(5),X**6*inv(6)+P0*v+L0*w,w-(1-X)*v]
        Us=[sum(int(iv[i,j])*mom[j]for j in range(6))for i in range(6)]
        tap4=(sum(f(d)*e for d,e in zip(ns0,Us))-(1-X)*v)*inv(4)
        F1=sum(d*d*f(d)*e for d,e in zip(ns0,Us))-16*tap4-P1*v-L1*w
        F2=sum(k(d)*e for d,e in zip(ns0,Us))+4*tap4*inv(3)+Us[4]*W8+Us[5]*W9-P2*v-L2*w
        g=O
        for a0 in guards:g*=X-a0
        A,r=divmod(F1,g);B,s0=divmod(F2,g)
        if r or s0:return "old donors not roots",st,r,s0
        out.append((st,A.degree(),B.degree(),A.gcd(B).degree(),str(A),str(B)))
    return out


def certify_original_moments():
    h=S.symbols("h")
    M=[2*(1-rho)-h,4+2*rho,6,8,10]
    assert S.expand(S.det(S.Matrix(3,3,lambda i,j:M[i+j]))-4*(h-10*rho**2+10*rho))==0
    assert M[2]*M[4]-M[3]**2==-4
    M=[S.sympify(v).subs(h,10*rho*(rho-1))for v in M]
    assert S.factor(M[0]*M[2]-M[1]**2)==-4*(4*rho-1)**2
    co=[4,10*rho-4,1-4*rho]
    assert all(S.expand(sum(co[j]*2**j*M[i+j]for j in range(3)))==0 for i in range(3))
    print("rank-two Hankel identity, shifted nonzero minor and clock quadratic verified",flush=True)
certify_original_moments()

prime,t1,r1=101,80,20
ctx=F.fmpz_mod_poly_ctx(prime)
X=ctx([0,1])
FFr=ctx(list(FF))
assert FFr.degree()==14 and FFr(t1)==0 and FFr.derivative()(t1)!=0
rb=[]
for q in G0[0]:
    rb.append(-int(q.numerator)*pow(int(q.denominator),-1,prime)%prime)
assert ctx(rb)(t1)==r1 and (1-4*r1)%prime!=0 and J(2*t1)%prime!=0
assert all(sum(co*t1**i*r1**j for (i,j),co in dd.items())%prime==0 for dd in [AA.to_dict(),*(g.to_dict() for g in G)])
ar=[54,84];dr=[65,100]
Qr=(1-4*r1)*X**2+(10*r1-4)*X+4
Hr=sum(int(co)*t1**i*r1**j*X**k for (i,j,k),co in lo.to_dict().items())
assert len({0,1,2,*ar,*dr})==7
assert Qr.degree()==Hr.degree()==2
assert all(Qr(v)==0 and Qr.derivative()(v)!=0 for v in ar)
assert all(Hr(v)==0 and Hr.derivative()(v)!=0 for v in dr)
assert all(v**3*(3*v*v-15*v+20)%prime!=0 for v in ar)
for v,w in [dr,dr[::-1]]:
    assert (4-2*v)*pow((2-(1-r1)*v)%prime,-1,prime)%prime==w
print("good place: 101; t=80 rho=20; clean labels {54,84}; harmonic raw labels {65,100}",flush=True)
from itertools import permutations
target=[('raw',2,2,0,'23*x^2 + 16*x + 10','87*x^2 + 71*x + 67'),('clean',3,3,0,'53*x^3 + 33*x^2 + 99*x + 7','46*x^3 + 77*x^2 + 14*x + 78')]
for a,b in permutations(ar):
    for z,s in permutations(dr):
        out=stage10(prime,t1,z,s,a,b)
        assert out==target,(a,b,z,s,out)
        print("physical raw pair",z,s,"clean pair",a,b,"deflated full-degree gcds",[(c,d,e,g)for c,d,e,g,*_ in out],flush=True)
print("stage 10:",target,flush=True)
