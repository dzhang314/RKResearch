#!/usr/bin/env python3
import sympy as S,flint as F
x,u,t,z,lam=S.symbols("x u t z lam")
p=2*t;r=t*z
M=z**3*(3*z*z-15*z+20)/16
BJ=S.Matrix(5,5,lambda i,j:S.factorial(i+1)*S.factorial(j+1)/S.factorial(i+j+4))
d=S.Matrix([[r**j-M*p**j for j in range(1,6)]])*BJ.inv()
mu=[S.expand((d*S.Matrix([S.factorial(i+1)*S.factorial(j)/S.factorial(i+j+2)for i in range(5)]))[0])for j in range(7)]
psi0=S.expand(sum(d))
R=u*u*(2-u)-4*(u-1)*(u-z)/(2-z)+lam*(u-1)*(u-2)*(u-z)
P2=(u-2)*(u-z)
def integ(P):
    poly=S.Poly(S.expand(P),u)
    return S.factor(S.cancel(sum(mj*mu[i]/t**i for (i,),mj in poly.terms())))
g0=integ(R*P2)-R.subs(u,0)*2*z*psi0/42
g1=integ(u*R*P2)
L=S.factor(S.cancel(g0.diff(lam)*g1.subs(lam,0)-g1.diff(lam)*g0.subs(lam,0)))

def J(x):return 132*x**5-330*x**4+300*x**3-120*x*x+20*x-1
E=S.Poly(S.expand(16*J(t*z)-16*M*J(2*t)),z).exquo(S.Poly(z-2,z)).as_expr()
Ln,Ld=S.fraction(L)
assert all(S.Poly(a,t,z).degree_list() in [(1,0),(0,1)] for a,m in S.factor_list(Ld)[1])
assert all(S.factor(a) in [t,z,z-1,z-2] for a,m in S.factor_list(Ld)[1])
Qp=S.Poly(Ln,t,z).exquo(S.Poly(z**4*(z-2),t,z)).as_expr()
C=F.fmpz_mpoly_ctx.get(["t","z"])
def f(u0):
    p=S.Poly(u0,t,z).clear_denoms()[1].primitive()[1]
    return C.from_dict({k:int(v) for k,v in p.terms()})
ee,gg=map(f,[E,Qp])
res=ee.resultant(gg,"z");rv=res.to_dict()
ff=F.fmpz_poly([rv.get((j,0),0) for j in range(res.degrees()[0]+1)])
T43=[a for a,m in ff.factor()[1] if a.degree()==43][0]
def md(A,tv,p):
    d={}
    for (a,b),w in A.to_dict().items():
        d[b]=(d.get(b,0)+int(w)*pow(tv,a,p))%p
    return F.fmpz_mod_poly_ctx(p)([d.get(j,0)for j in range(max(d)+1)])

assert ff.degree()==48 and sorted((a.degree(),m)for a,m in ff.factor()[1])==[(1,5),(43,1)]
assert not(ff % F.fmpz_poly([0,1])**5)
print("exact two raw moments leave one irreducible degree-43 t factor")
pp,tv,zv=23,21,21
ctx=F.fmpz_mod_poly_ctx(pp)
pol=ctx([int(v)%pp for v in T43])
assert pol.degree()==43 and not pol(tv) and pol.derivative()(tv)
a,b=md(ee,tv,pp),md(gg,tv,pp)
assert a.degree()==4 and b.degree()==8 and a.gcd(b)==ctx([-zv,1])
def modu(w):
    return int(w.p)*pow(int(w.q),-1,pp)%pp
def eval0(w):
    return modu(S.cancel(w.subs({t:tv,z:zv})))
g11,g10=eval0(g1.diff(lam)),eval0(g1.subs(lam,0))
g01,g00=eval0(g0.diff(lam)),eval0(g0.subs(lam,0))
assert g11 or g01
lv=(-g10*pow(g11,-1,pp) if g11 else -g00*pow(g01,-1,pp))%pp
assert lv==17 and not ((g01*lv+g00)%pp or (g11*lv+g10)%pp)
X=ctx([0,1]);O=ctx([1])
def inv(a):return pow(int(a)%pp,-1,pp)

moments=[eval0(mu[j+3]/t**(j+3)-(z+3)*mu[j+2]/t**(j+2)+(2+3*z)*mu[j+1]/t**(j+1)-2*z*mu[j]/t**j)for j in range(4)]
moments[0]=(moments[0]+eval0(2*z*psi0/42))%pp
assert moments==[10,21,4,12]
m0,m1,m2,m3=moments
de=(m0*m2-m1*m1)%pp
assert de
b0=(m1*m2-m0*m3)*inv(de)%pp; c0=(m1*m3-m2*m2)*inv(de)%pp
hull=X*X+b0*X+c0
assert hull==X*X+22*X+4
R0=X*X*(2-X)-4*(X-1)*(X-zv)*inv(2-zv)+lv*(X-1)*(X-2)*(X-zv)
def J0(x):return 132*(tv*x)**5-330*(tv*x)**4+300*(tv*x)**3-120*(tv*x)**2+20*tv*x-1
fun=zv*zv*(2-zv);k=zv*zv*(zv-1)*(3*zv-7)*inv(3)%pp
V0=[1,2,zv]
S0=-3*J0(2)*inv(4)%pp
assert S0
MS=[J0(1)%pp,-J0(2)*inv(4)%pp,(J0(zv)-S0*k)*inv(fun)%pp]
m0=ctx([])
for a,b in zip(V0,MS):
    p0=O
    for aa in V0:
        if aa!=a:p0*=(X-aa)*inv(a-aa)
    m0+=b*p0
W=(15*(X-zv)*(X-2)*(R0-X*X*(2-X))-(3*X*X+3*X-14)*R0-X**3*(3*X*X-15*X+20))*inv(12)
test=J0(X)-R0*m0-S0*W

assert hull.gcd(test)==hull
assert sorted((int(a),m)for a,m in hull.roots())==[(7,1),(17,1)]
print("corrected hull filter and literal-origin subtraction: moments 10,21,4,12; hull splits at 7 and 17")

# Exact clean7 fourth/fifth calibration of its two affine pure profiles.
v6=z*z*(2-z);w5=-S.Rational(4,3);w6=z*z*(z-1)*(3*z-7)/3
w7=-z**3*(3*z*z-15*z+20)/12
def rawtap(a):
    nx=[1,2,z]
    p0=S.Poly(S.prod(x-b for b in nx if b!=a)/S.prod(a-b for b in nx if b!=a),x)
    return S.cancel(sum(p0.nth(j)*m for j,m in enumerate([z*z/2,z**3/3,z**4/4]))/a)
u1,u2,uz=map(rawtap,[1,2,z]);sz=uz*v6;s2=w7-(z-1)*sz;s1=-s2-sz
q0=3*z*z-15*z+20
kz=3*(z**3-3*z*z-3*z+12)/q0
assert S.cancel(s1+4*s2+z*z*sz-kz*w7)==0
assert S.cancel(u1+32*u2+z**5*uz-z**6/6+kz*w7/3)==0
assert S.cancel((u2+s2/4)*w5+uz*w6+(z-2)*(3*z-8)*w7/q0)==0
def next10(p,t,z,lam,a,b):
    ctx=F.fmpz_mod_poly_ctx(p)
    X=ctx([0,1]);O=ctx([1]);Z=ctx([])
    def inv(v):return pow(int(v)%p,-1,p)
    def val(A,x0):return int(A(x0)) if isinstance(A,type(X)) else A%p
    def JJ(X):return 132*(t*X)**5-330*(t*X)**4+300*(t*X)**3-120*(t*X)**2+20*t*X-1
    q=3*z*z-15*z+20
    f=z*z*(2-z)
    k=z*z*(z-1)*(3*z-7)*inv(3)%p
    S0=-3*JJ(2)*inv(4)%p
    W5=-4*inv(3)%p; W6=k; W7=-z**3*q*inv(12)%p
    R=X*X*(2-X)-4*(X-1)*(X-z)*inv(2-z)+lam*(X-1)*(X-2)*(X-z)
    def card(ns,a):
        pol=O
        for b in ns:
            if b!=a:pol*=(X-b)*inv(a-b)
        return pol
    def rc(ns,a,mom):
        pp=card(ns,a)
        return sum(int(pp[j])*v for j,v in enumerate(mom))
    ns=[1,2,z]
    def taps(ns,x,v,w,n=3,last=0):
        mom=[(x*x-v)*inv(2),(x**3-v)*inv(3),(x**4+(x-2)*v)*inv(4),(x**5+(x*x+x-3)*v-w)*inv(5),last][:n]
        return [rc(ns,a,mom)*inv(a)for a in ns]
    mp=sum(card(ns,a)*mv for a,mv in zip(ns,[JJ(1),-JJ(2)*inv(4),(JJ(z)-S0*k)*inv(f)]))
    Wr=(JJ(X)-R*mp)*inv(S0)
    T6=[v%p for v in taps([1,2],z,f,W6,2)]
    Kz=3*(z**3-3*z*z-3*z+12)*inv(q)%p
    K=3+(Kz-3)*(X-2)*inv(z-2)
    L=-(3*z-8)*(X-2)*inv(q)
    def cal(x,v,w,Us):
        S1=Us[0]
        Sz=(w-(1-x)*v+S1)*inv(z-2)%p
        S2=((1-x)*v-S1-Sz)%p
        aw=(Us[1]+S2*inv(4))*W5
        if len(Us)>2:aw+=Sz*inv(f)*W6+(Us[2]-Sz*inv(f))*W7
        if (sum(u*a**4 for a,u in zip(ns,Us))-(x**5+(x*x+x-3)*v-w)*inv(5))%p:
            raise ArithmeticError("actual fourth scalar predecessor equation")
        P=(sum(u*a**5 for a,u in zip(ns,Us))-x**6*inv(6)+val(K,x)*w*inv(3))*inv(v)%p
        Q=(S1+4*S2+z*z*Sz-val(K,x)*w)*inv(v)%p
        H=(aw-val(L,x)*w)*inv(v)%p
        return P,Q,H
    va=val(R,a);vb=val(R,b);wa=val(Wr,a);wb=val(Wr,b)
    wfun=(15*(X-z)*(X-2)*(R-X*X*(2-X))-(3*X*X+3*X-14)*R-X**3*(3*X*X-15*X+20))*inv(12)
    if val(wfun,a)!=wa or val(wfun,b)!=wb:return "actual old raw head equation"
    Ta=[u%p for u in taps(ns,a,va,wa)];Tb=[u%p for u in taps(ns,b,vb,wb)]
    try:
        ca=cal(a,va,wa,Ta);cb=cal(b,vb,wb,Tb);cz=cal(z,f,W6,T6)
    except ArithmeticError:return "actual old raw scalar moment"
    p3,q3,h3=[sum(card([1,2,z,a],j)*k for j,k in zip([1,2,z,a],xs))for xs in zip([-inv(6),0,0],[5*inv(3),-1,0],cz,ca)]
    if [val(c,b)for c in [p3,q3,h3]]!=list(cb):return "actual old raw pure advance"
    ns=[1,2,z,a,b];out=[]
    for status,v,w,guards in [("clean",Z,JJ(X)*inv(S0),[2,z]),("raw",R,Wr,[1,2,z,a,b])]:
        Us=taps(ns,X,v,w,5,X**6*inv(6)+p3*v-K*w*inv(3))
        M=[(1-X)*v,w+(1-X)*v,q3*v+K*w]
        M=[j-Us[0]-a**k*va*Us[3]-b**k*vb*Us[4]for k,j in enumerate(M)]
        Sz=(M[1]-2*M[0])*inv(z-2)
        S2=M[0]-Sz
        F1=M[2]-4*S2-z*z*Sz
        AW=(Us[1]+S2*inv(4))*W5+Sz*inv(f)*W6+(Us[2]-Sz*inv(f))*W7+Us[3]*wa+Us[4]*wb
        F2=AW-h3*v-L*w
        g=O
        for k in guards:g*=X-k
        d,r=divmod(F1,g);e,s=divmod(F2,g)
        if r or s:return "bad expected old root",status,r,s
        out.append((status,d.degree(),e.degree(),d.gcd(e).degree(),str(d),str(e)))
    return out

for a,b in [(7,17),(17,7)]:
    out=next10(pp,tv,zv,lv,a,b)
    assert [(a0,b0,c0,d0)for a0,b0,c0,d0,_,_ in out]==[("clean",4,4,0),("raw",1,1,0)]
    assert [v for row in out for v in row[4:]]==[
      "13*x^4 + 16*x^3 + 9*x^2 + 10*x + 10",
      "9*x^4 + 8*x^3 + 16*x^2 + 10*x + 10","18*x + 11","4*x + 6"]
print("new actual stage-10 gates: both raw-clock orders have full-degree coprime clean quartics and raw linears")
