#!/usr/bin/env python3
import sympy as S
from flint import arb,arb_poly,ctx

a,b,x,s,p=S.symbols("a b x s p")
def jac(n):
    return S.Poly(S.jacobi(n,1,1,2*x-1),x,domain=S.QQ).monic().as_expr()
J5,J6=jac(5),jac(6)
assert S.gcd(S.Poly(J5,x),S.Poly(J6,x)).degree()==0
K=-(1-x)*J6/7
assert S.Poly(S.diff(K,x),x).LC()==1
for j in range(6):
    assert S.integrate(x**(j+2)*S.diff(K,x),(x,0,1))==0
f=lambda p,t:p.subs(x,t)
Delta=S.expand(f(J5,a)*f(J6,b)-f(J5,b)*f(J6,a))
F=S.expand(((x-1)*(x-a)*(x-b))**2)
T=S.Poly(F,x).integrate().as_expr()
Ori=S.expand(f(K,b)*(f(T,a)-f(T,1))-f(K,a)*(f(T,b)-f(T,1)))
def exact_div(n,d):
    z,r=S.div(n,d,a)
    assert r==0
    return S.expand(z)
def symm(q):
    P,r,ma=S.symmetrize(q,(a,b),formal=True)
    assert r==0
    e0,e1=[r0[0]for r0 in ma]
    pp=S.Poly(P.subs({e0:s,e1:p}),s,p,domain=S.QQ)
    return pp.clear_denoms()[1].primitive()[1].as_expr()
u=symm(exact_div(Delta,a-b))
v=symm(exact_div(Ori,(a-b)*(a-1)*(b-1)))
assert S.Poly(u,p).degree()==S.Poly(v,p).degree()==5
Q=lambda t:S.Poly(t,s,domain=S.QQ)
re=Q(S.resultant(u,v,p))
fac=re.factor_list()[1]
assert [(f0.degree(),e)for f0,e in fac]==[(1,3),(12,1),(20,1)]
assert fac[0][0]==Q(s-1)
V12,V20=fac[1][0],fac[2][0]
print("Exact symmetric pair conditions: resultant factors (s-1)^3 and irreducibles of degrees 12 and 20.")

# In the quadratic clock quotient the two Jacobi values both vanish iff
# both coefficients of this linear remainder vanish.
r=S.Poly(S.rem(J6,x*x-s*x+p,x),x)
c0,c1=r.nth(0),r.nth(1)
rp=Q(S.resultant(c0,c1,p))
assert rp.monic()==(Q((s-1)**3)*V12).monic()
vu=S.gcd(*(S.Poly(q.subs(s,1),p,domain=S.QQ)for q in (u,v))).monic()
vp=S.gcd(*(S.Poly(q.subs(s,1),p,domain=S.QQ)for q in (c0,c1))).monic()
assert vu==vp==S.Poly((429*p**3-198*p**2+27*p-1)/429,p,domain=S.QQ)

L=S.Poly(S.subresultants(u,v,p)[-2],p)
assert L.degree()==1
l,k=Q(L.nth(1)),Q(L.nth(0))
def subst(z,pp,m):
    r=Q(0)
    for a in S.Poly(z,p).all_coeffs():r=(r*pp+Q(a)).rem(m)
    return r
def rebuild(m):
    assert S.gcd(l,m).degree()==0
    q=(-k*S.invert(l,m)).rem(m)
    assert all(subst(z,q,m).is_zero for z in (u,v))
    return q
q12=rebuild(V12)
assert all(subst(z,q12,V12).is_zero for z in (c0,c1))
print("All degree-12 and s=1 candidates are exactly Jacobi polar; no bidegree or linear-reconstruction exception.")
q20=rebuild(V20)
di=(Q(s*s)-4*q20).rem(V20)
for f0 in (di,q20,Q(1-s)+q20):
    assert S.gcd(V20,f0).degree()==0
assert S.gcd(rp,V20).degree()==0
assert V20.count_roots()==2
ctx.dps=245
B=lambda t:arb(str(t))
P=lambda q:arb_poly([B(q.nth(j))for j in range(q.degree()+1)])
X=arb_poly([0,1])
j5,j6=map(lambda q:P(S.Poly(q,x)),(J5,J6))
rows=[((".71026",".71028"),("-.04989","-.04986"),(".76013",".76016")),
      ((".81510",".81513"),(".20663",".20667"),(".60845",".60849"))]
ints=V20.intervals(eps=S.Rational("1e-88"))
assert len(ints)==len(rows)
for ((l0,r0),e),bds in zip(ints,rows):
    assert e==1
    s0=B(l0).union(B(r0))
    dd=P(di)(s0)
    assert dd>0
    a0,b0=(s0-dd.sqrt())/2,(s0+dd.sqrt())/2
    for u,(l,h) in zip((s0,a0,b0),bds):assert B(l)<u<B(h)
    for z in (a0,b0):
        assert 0 not in j5(z) and 0 not in j6(z)
    q=j6-j5*(j6(b0)/j5(b0))
    assert 0 in q(a0) and 0 in q(b0)
    xs=[a0,b0]
    def div(p0,z):
        f0=p0.coeffs()
        g=[B(0)]*(len(f0)-1)
        for j in range(len(f0)-1,0,-1):
            u=f0[j];g[j-1]=u;f0[j-1]+=z*u
        assert 0 in f0[0] and abs(f0[0])<B("1e-28")
        return arb_poly(g)
    pr=X*div(div(q,a0),b0)
    assert pr.degree()==5 and 0 not in pr[5]
    pp=pr.integral()*((X-1)*(X-a0)*(X-b0))**2
    g=pp.integral()(B(1))
    assert 0 in g and abs(g)<B("1e-28")
print("Exactly two nonpolar unordered real pairs, both actual degree-five paired primitives; one genuine exterior clock.")
print("Old geometry only. No signed scalar attachment, chronological row or full ordinary-order claim.")
